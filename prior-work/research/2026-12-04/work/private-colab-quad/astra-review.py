"""Independent exact tests of the four-axis cap and distorted suffix laws."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parent
DRIVER = ROOT / "compare.py"
BASE = ROOT.parent / "private-root-balance" / "colab-result.json"
assert sha256(DRIVER.read_bytes()).hexdigest() == "4f439cd8c8cc9d934f693bdd3ab68cbf3d5e082efbc50eef54b8b64bcc5186af"
assert sha256(BASE.read_bytes()).hexdigest() == "177b0b88684735e7d710293c1bea0d94acd54041a4ccfeaec9b8674dc5f5fbf5"
quad = runpy.run_path(str(DRIVER))
shapes = quad["SHAPES"]


def worst_height(p, shape, first):
    """Cap the largest survivors iteratively and distribute what remains."""
    rows = tuple(F(p - n, p) for n in shape) + (F(1),) * (p - 4 - len(shape))
    budget = F(4, p * (p - 1))
    heights = []
    for hit in set(rows):
        shares = list(rows)
        shares[shares.index(hit)] -= budget
        shares.sort()
        remaining = F(1)
        total = sum(shares)
        while len(shares) > 1 and remaining * shares[-1] > first * total:
            total -= shares.pop()
            remaining -= first
        heights.append(remaining / total)
    return max(heights)


def atoms(p, pair, c):
    f, g = pair
    return 1 - c*f, c*(f - g/p**2), c*g/p**2


def moment(p, pair, c):
    """Use D=3+K conditional on D>=3, with geometric K on 0,1,..."""
    a, b, tail = atoms(p, pair, c)
    k1 = F(1, p - 1)
    k2 = F(p + 1, (p - 1)**2)
    k3 = F(p**2 + 4*p + 1, (p - 1)**3)
    return a + 8*b + tail*(27 + 27*k1 + 9*k2 + k3)


def assess():
    checks = {"candidate_pairs": 0, "predecessor_caps": 0, "mass_and_moment": 0}
    p19_ratios = []
    for p, index in product(quad["PRIMES"], range(len(shapes))):
        old = quad["ordinary"](p)
        c = F(7, 5) if p == 19 else F(1)
        for f, g in quad["candidate_pairs"](p, shapes[index], expanded=True):
            if (f, g) != old:
                assert p*worst_height(p, shapes[index], f) == g
                for predecessor in shapes[:index + 1]:
                    assert p*worst_height(p, predecessor, f) <= g
                    checks["predecessor_caps"] += 1
            checks["candidate_pairs"] += 1
            actual = atoms(p, (f, g), c)
            original = atoms(p, old, c)
            assert all(x > 0 for x in actual) and sum(actual) == 1
            ratio = max(x / y for x, y in zip(actual, original))
            assert ratio == quad["rho"](p, (f, g), c)
            assert moment(p, (f, g), c) == 1 + c*(quad["cube"](p, (f, g)) - 1)
            if p == 19 and quad["rho"](p, (f, g)) < ratio:
                p19_ratios.append((f, g))
            checks["mass_and_moment"] += 1
    ordinary = json.loads(BASE.read_bytes())["results"][0]
    total = sum(F(ordinary[k]) for k in ("rolling_prefix", "finite_suffix", "analytic_tail"))
    assert total == quad["CONTROL"]
    return {"checks": checks, "ordinary_total": str(total),
            "c19_first_atom_raises_rho_for_distinct_pairs": len(set(p19_ratios))}


def classify(result):
    raw = result.read_bytes()
    cube = json.loads(raw)
    assert cube["driver_sha256"] == sha256(DRIVER.read_bytes()).hexdigest()
    assert cube["input_sha256s"] == quad["PINS"]
    assert "Result SHA256 " + sha256(raw).hexdigest() in (ROOT / "hosted.log").read_text(encoding="utf-8-sig")
    profiles = {}
    for row in cube["records"]:
        key = tuple(shapes.index(tuple(part)) for part in row["shapes"])
        assert key not in profiles
        assert row["strict"] == (F(row["bound"]) < 1)
        for p, i, pair in zip(quad["PRIMES"], key, row["caps"]):
            f, g = map(F, pair)
            assert (f, g) == quad["ordinary"](p) or g >= p*worst_height(p, shapes[i], f)
        profiles[key] = row
    assert set(profiles) == set(product(range(5), repeat=4))
    direct = {k for k, row in profiles.items() if row["strict"]}
    closed = {predecessor for k in direct for predecessor in product(*(range(i + 1) for i in k))}
    agy = {(0, 0, i, 0) for i in range(5)} | {(0, 1, 0, 0)}
    earlier = {(0, 0, i, j) for i in (0, 1) for j in range(5)} | agy
    assert len(earlier) == 14
    new = closed - earlier
    ceilings = sorted(k for k in new if not any(k != z and all(i <= j for i, j in zip(k, z)) for z in closed))
    return {"result_sha256": sha256(raw).hexdigest(), "direct": len(direct), "closed": len(closed),
            "old_confirmed": len(earlier & closed), "new": len(new),
            "known_union": len(earlier | closed), "new_ceilings": [
                {"indices": k, "upper": profiles[k]["bound"]} for k in ceilings]}


if __name__ == "__main__":
    receipt = assess()
    result = ROOT / "result.json"
    if result.is_file():
        receipt.update(classify(result))
    print(json.dumps(receipt, indent=2))
