"""Read-only audit of a saved extended ladder table. No recurrence evaluation."""
import gzip
import hashlib
import itertools
import json
import sys
import zipfile
from fractions import Fraction as F
from pathlib import Path

import numpy as np


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**i * x * determinant([r[:i] + r[i+1:] for r in rows[1:]])
               for i, x in enumerate(rows[0]) if x)


def exact_opt(levels, coefficients):
    # Coordinates = displayed tail probabilities at nonlowest levels, then excess.
    n = len(levels)
    rows = [[-int(i == j) for j in range(n)] for i in range(n)]
    rhs = [F(0)] * n
    for i in range(n-2):
        rows.append([int(j == i+1) - int(j == i) for j in range(n)])
        rhs.append(F(0))
    rows.append([1] + [0] * (n-1))
    rhs.append(F(1))
    for i,k in enumerate(levels[1:]):
        rows.append([int(j >= i) for j in range(n)])
        rhs.append(F(1,3**(k-2)))
    rows.append([0] * (n-1) + [1])
    rhs.append(F(1,3**(levels[-1]-1)))
    points = set()
    for selection in itertools.combinations(range(len(rows)),n):
        matrix = [rows[i] for i in selection]
        b = [rhs[i] for i in selection]
        d = determinant(matrix)
        if not d:
            continue
        point = tuple(F(determinant([row[:j] + [u] + row[j+1:] for row,u in zip(matrix,b)]),d)
                      for j in range(n))
        if all(sum(a*x for a,x in zip(row,point)) <= ub for row,ub in zip(rows,rhs)):
            points.add(point)
    return max(sum(a*x for a,x in zip(coefficients,point)) for point in points)


def read_map(path):
    raw = gzip.decompress(path.read_bytes())
    return json.loads(raw), hashlib.sha256(raw).hexdigest()


f = Path(sys.argv[1])
values, canon = read_map(f)
if len(sys.argv) > 2:
    prev, _ = read_map(Path(sys.argv[2]))
else:
    with zipfile.ZipFile('outputs/Exactly-two-S12-checkpoints.zip') as archive:
        gz = archive.read(next(k for k in archive.namelist() if k.endswith('stage2-corners.json.gz')))
    raw = gzip.decompress(gz)
    assert hashlib.sha256(raw).hexdigest() == 'a8f95dd017fec3072805a5ee9c94875ce2385c6dd7e744d76704696c250cafc7'
    prev = json.loads(raw)
assert all(values[k] == v for k,v in prev.items())
primes = (7,11,13,17,19,23,29,31,37,41,43,47)
bare = (2,3,3,3,3,3,4,4,4,4,4,4)
higher = (2,2,3,3,3,3,3,3,3,3,3,3)
numerators = (0,1,2,3,3,5,7,7,7,11,11,11)
full = {62208:29,124416:31,248832:37,497664:41}[len(values)]
levels = [tuple(range(1,a+1)) if p<=full else (3,4) for p,a in zip(primes,bare)]
shape = tuple(map(len,levels))
keys = (''.join(map(str,v)) for v in itertools.product(*levels))
table = np.fromiter((values[k] for k in keys),dtype=object).reshape(shape)
scale = 10**24
sat = table[tuple(-1 for _ in shape)]
plane = np.empty(shape,dtype=object)
plane.fill(sat)
total = F(sat,scale)
for i, (p,a,b,num,lvl) in enumerate(zip(primes,bare,higher,numerators,levels)):
    differences = np.diff(table,axis=i)
    slopes = [np.take(differences,j,axis=i).min() for j in range(len(lvl)-1)]
    additions = [-sum(slopes[j:]) for j in range(len(lvl))]
    broadcast_shape = [1] * len(shape)
    broadcast_shape[i] = len(lvl)
    plane += np.array(additions,dtype=object).reshape(broadcast_shape)
    c = 1 / ((p-a-F(b,p-1))*(1-F(num,p-2)))
    payment = exact_opt(lvl,[F(m,scale) for m in slopes]+[c])
    total += payment - F(sum(slopes),scale)
assert (plane-table).min() == 0
print('corners',len(values),'preserved',len(prev),'canonical',canon,'B',total,
      'total',total+F(87,910),'strict_margin',F(823,910)-total,flush=True)
