"""Read only the interval receipts and re-optimize the signed objective exactly."""
import ast
import hashlib
import itertools
import json
import sys
from fractions import Fraction as F
from pathlib import Path

helper = Path(__file__).with_name('audit_extended_ladder_maps.py')
parsed = ast.parse(helper.read_text())
parsed.body = [n for n in parsed.body if isinstance(n, ast.FunctionDef)
               and n.name in {'determinant','exact_opt'}]
exec(compile(parsed, str(helper), 'exec'))
source = Path(sys.argv[1]).read_text(encoding='utf-8-sig')
receipt = (json.loads(next(line[8:] for line in source.splitlines() if line.startswith("SUMMARY ")))
           if not source.lstrip().startswith('{') else json.loads(source))
agy_path = Path.home()/'.gemini/antigravity-cli/brain/b3970e8c-bf36-44cc-abeb-88768e6025cb/scratch/verify/supermodular_three_mixed_cofactors_scout.json'
data = agy_path.read_bytes()
assert hashlib.sha256(data).hexdigest() == receipt['scout_receipt_sha256']
agy = json.loads(data)
ref = agy['schedules']['S13']
scale = receipt['scale']
assert scale == 10**24 and int(ref['fixed_up']) == receipt['fixed_upper_scaled']
profiles = receipt['profiles_unfixed_scaled']
assert len(profiles) == 34 and all(l<=u for l,u in profiles.values())
sat_lo,sat_hi = profiles['SAT']
up = int(ref['u_sat_up']) - int(ref['fixed_up'])
assert max(sat_lo,up-int(agy['sat_interval_width_scaled'])) <= min(up,sat_hi)
result = F(sat_hi+int(ref['fixed_up']),scale)
edges = 0
for p in ref['axes']:
    x = ref['payments'][str(p)]
    max_k = int(x['fc'])
    levels = tuple(range(1,max_k+1))
    intervals = [profiles['LOW']]+[profiles[f'{p}:{k}'] for k in levels[1:]]
    delta = [(l2-u1,u2-l1) for (l1,u1),(l2,u2) in zip(intervals,intervals[1:])]
    assert [list(ab) for ab in delta] == receipt['edges_and_vertices'][str(p)]['edges_scaled']
    assert all(ref_lower<=u for (_,u),ref_lower in zip(delta,x['slopes_lo_scaled']))
    edges += len(delta)
    slopes = [F(l,scale) for l,u in delta]
    result += exact_opt(levels,slopes+[F(x['c_sat'])]) - sum(slopes)
total = result+F(87,910)
assert edges==32 and total==F(receipt['total']) and 1-total==F(receipt['margin'])
print('34 profiles; 32 edge intervals; exact signed LP; independent total',total,
      'actual margin',1-total,'above AGY total by',total-F(ref['total_35_55']))
