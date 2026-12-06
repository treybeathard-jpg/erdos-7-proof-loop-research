"""Independently reconstruct the integral witness in LTS notes 1431126/1433219."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json

path = Path(__file__).resolve().parents[1] / "outputs/X81-fixed-anchor-test.json"
data = json.loads(path.read_bytes())
period = data["old_period"]
anchors = list(zip(data["anchor_moduli"], data["anchor_residues"], strict=True))
free = list(zip(data["free_old_divisors"], [26,71,23,20,212,527,125,311,1070,104], strict=True))
divisors = [d for d in range(1, period+1) if period % d == 0]
assert sorted(d for d, _ in anchors+free) == divisors[1:]

def survives(x, rows):
    return all(x % d != r for d,r in rows)

def in_exterior(x):
    cross = x % 7 == 1 or x % 11 == 1
    deep = x % 9 == 0 or x % 27 == 3 or x % 81 == 12 or (x % 9 == 6 and cross)
    return x % 3 == 0 and cross and deep

old = {x for x in range(period) if survives(x, anchors)}
ext = {x for x in range(period) if in_exterior(x)}
remaining = old-ext
holes = {x for x in remaining if survives(x, free)}
maxima = [max(Counter(x % d for x in holes).values(), default=0) for d in divisors]
compression = sum(maxima)
margin = 2128896*len(holes) - 671837*compression
actual = (len(old), len(ext), len(old & ext), len(remaining), len(holes), compression, margin)
expected = (2169, 374, 330, 1839, 1682, 4879, 302910349)
assert actual == expected, (actual, expected)
print(json.dumps(dict(zip(("R0","U","intersection","residual","holes","C","five_prime_margin"), actual)) |
    {"scope":"one integral witness only","command":"python -B -I -X utf8 work/x81_public_primal.py",
     "script_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),"fixture_sha256":sha256(path.read_bytes()).hexdigest()}))
