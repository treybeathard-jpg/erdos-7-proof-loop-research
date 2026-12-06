"""Postprocess the private hosted census with compatible exact scalar upper bounds."""

from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT.parent / "private-root-balance"
OUT = ROOT.parents[1] / "outputs"
PRIMES = (11, 13, 17, 19)
SHAPES = ((1, 1, 1, 1), (2, 1, 1), (2, 2), (3, 1), (4,))
UNIT = 10**22
CONTROL = F(2586034510858107796779, 2500000000000000000000)
ORD_CAPS = tuple((F(p-1, p*(p-5)), F(p-1, p-5)) for p in PRIMES)
INPUTS = {
    ARCHIVE / "colab-result.json": "177b0b88684735e7d710293c1bea0d94acd54041a4ccfeaec9b8674dc5f5fbf5",
    ARCHIVE / "hosted-root-balance.py": "3594025c1ecd894b2134aa73cc595d630bb44b5a5664899463f058fd8b77daf3",
    OUT / "S4-balanced17-max2-native.json": "e1f6f24515d41fc576ce2710f60acdece18b26646e2c759958c2814dfe241239",
    OUT / "S4-root-balance-split289-native.json": "af96b04de752dcb98b07b43cab8083505bb7a6c0f64df6f881d9f10d7a14d705",
    OUT / "S4-balanced11-13-289-native.json": "8a80007ad2f6e9540f57c8b9e6ec2e36abc1d2839cbe1ecd88cce2d68042d875",
    ROOT / "compare.py": "4f439cd8c8cc9d934f693bdd3ab68cbf3d5e082efbc50eef54b8b64bcc5186af",
}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


@cache
def statistics(p, cap):
    f, gamma = cap
    c = F(7, 5) if p == 19 else F(1)
    atom = (1-c*f, c*(f-gamma/p**2), c*gamma/p**2)
    assert min(atom) > 0 and sum(atom) == 1
    excess = c*(f+gamma/(p*(p-1)))
    stop = (1+excess, excess, c*gamma/(p*(p-1)))
    conditional_cube = 27 + F(27, p-1) + F(9*(p+1), (p-1)**2) + F(p**2+4*p+1, (p-1)**3)
    third = atom[0] + 8*atom[1] + conditional_cube*atom[2]
    return atom, stop, third


@cache
def transfer(p, target, reference):
    new_atoms, new_stops, new_third = statistics(p, target)
    old_atoms, old_stops, old_third = statistics(p, reference)
    atom_ratio = max(x/y for x, y in zip(new_atoms, old_atoms))
    hinge_ratio = max(x/y for x, y in zip(new_stops, old_stops))
    assert 0 < hinge_ratio <= atom_ratio and atom_ratio >= 1
    return atom_ratio, hinge_ratio, new_third/old_third


def factors(target, reference):
    return tuple(prod(col) for col in zip(*(transfer(p, t, r) for p, t, r in zip(PRIMES, target, reference))))


def old_anchors():
    source = json.loads((ARCHIVE / "colab-result.json").read_bytes())
    assert source["prefix"] == 16000 and source["finite_scalar_limit"] == 300000
    anchors = {}
    for r in source["results"]:
        cap = tuple(tuple(map(F, r["factor_caps"][str(p)])) for p in PRIMES)
        anchors[r["case"]] = (cap, F(r["finite_suffix"]), F(r["analytic_tail"]))
    base, finite, tail = anchors["ordinary_saturated_control"]
    assert base == ORD_CAPS and finite + tail + F(source["results"][0]["rolling_prefix"]) == CONTROL
    base = anchors["balanced_11_13_17"][0]
    for path, label in ((OUT / "S4-balanced17-max2-native.json", "max2"),
                        (OUT / "S4-root-balance-split289-native.json", "split_2_1")):
        row = next(r for r in json.loads(path.read_bytes())["results"] if r["label"] == label)
        cap17 = (F(row["first17_cap"]), F(row["deeper17_gamma"]))
        anchors[label] = (base[:2]+(cap17, base[3]), F(row["finite_suffix"]), F(row["analytic_tail"]))
    path = OUT / "S4-balanced11-13-289-native.json"
    for row in json.loads(path.read_bytes())["results"]:
        k = row["effective_289_cap"]
        if k is not None:
            gamma = 1/(1-F(row["pure_17_union_cap"]))
            caps = base[:2]+((gamma/17, gamma), base[3])
            anchors[f"effective_289_at_most_{k}"] = (caps, F(row["finite_suffix"]), F(row["analytic_tail"]))
    return anchors


def downward(keys):
    return {t for k in keys for t in product(*(range(i+1) for i in k))}


def maximal(keys):
    return sorted(k for k in keys if not any(k != s and all(i <= j for i, j in zip(k, s)) for s in keys))


def describe(keys, old, grid, scored):
    closed = downward(keys)
    return {"direct": len(keys), "closure": len(closed), "old_confirmed": len(old & closed),
            "new_since_prior": len(closed - old), "combined_known": len(old | closed),
            "extra_over_hosted_closure": len(closed - grid),
            "by_shape_19": [sum(k[3] == i for k in closed) for i in range(5)],
            "maximal": [{"profile_indices": list(k), "upper": str(scored[k])} for k in maximal(keys)]}


def main(preview=False):
    for path, expected in INPUTS.items():
        assert digest(path) == expected, path
    anchors = old_anchors()
    result_path = ROOT / "result.json"
    result_hash = digest(result_path)
    if not preview:
        assert "Result SHA256 " + result_hash in (ROOT / "hosted.log").read_text(encoding="utf-8-sig")
    src = json.loads(result_path.read_bytes())
    assert src["linux"] == "Linux" and src["driver_sha256"] == INPUTS[ROOT / "compare.py"]
    assert F(src["controls"]["ordinary"]) == CONTROL
    profiles = {}
    for row in src["records"]:
        key = tuple(SHAPES.index(tuple(s)) for s in row["shapes"])
        assert key not in profiles
        caps = tuple(tuple(map(F, pair)) for pair in row["caps"])
        profiles[key] = (row, caps)
        if "replayed" in row:
            r = row["replayed"]
            anchors["hosted_" + "".join(map(str,key))] = (caps, F(r["finite_suffix"]), F(r["analytic_tail"]))
    assert set(profiles) == set(product(range(5), repeat=4))
    old = {(0, 0, i, j) for i in (0, 1) for j in range(5)} | {(0, 0, i, 0) for i in range(5)} | {(0, 1, 0, 0)}
    assert len(old) == 14
    ordinary, finite_ord, tail_ord = anchors["ordinary_saturated_control"]
    hosted, atom_bounds, hinge_bounds, traces = {}, {}, {}, {}
    for k, (row, target) in profiles.items():
        ar, _, mr = factors(target, ordinary)
        scaled = F(row.get("retuned_bound", row["grid_bound"]))
        prefix = scaled - finite_ord*ar - tail_ord*mr
        assert prefix > 0 and (UNIT*prefix).denominator == 1
        direct = F(row["bound"])
        if "replayed" in row:
            r = row["replayed"]
            assert prefix + F(r["finite_suffix"]) + F(r["analytic_tail"]) == F(r["upper"])
            assert direct == min(scaled, F(r["upper"]))
        else:
            assert direct == scaled
        assert row["strict"] == (direct < 1)
        atoms, hinges, moments = [], [], []
        for label, (ref, finite, tail) in anchors.items():
            atom, hinge, moment = factors(target, ref)
            atoms.append((finite*atom, label, atom))
            hinges.append((finite*hinge, label, hinge))
            moments.append((tail*moment, label, moment))
        af, alabel, aratio = min(atoms)
        hf, hlabel, hratio = min(hinges)
        at, tlabel, tratio = min(moments)
        upper_a, upper_h = prefix+af+at, prefix+hf+at
        assert upper_h <= upper_a <= direct
        hosted[k], atom_bounds[k], hinge_bounds[k] = direct, upper_a, upper_h
        traces[k] = {"profile": row["shapes"], "caps": row["caps"], "prefix": str(prefix),
                     "hosted": str(direct), "atom_upper": str(upper_a), "hinge_upper": str(upper_h),
                     "atom_source": alabel, "atom_ratio": str(aratio), "atom_finite": str(af),
                     "hinge_source": hlabel, "hinge_ratio": str(hratio), "hinge_finite": str(hf),
                     "tail_source": tlabel, "tail_ratio": str(tratio), "tail": str(at)}
    raw, pointwise, convex = ({k for k,v in tab.items() if v < 1} for tab in (hosted, atom_bounds, hinge_bounds))
    grid = downward(raw)
    all_closed = downward(convex) | old
    extra = all_closed - (old | grid)
    selected = set(maximal(convex)) | set(maximal(pointwise))
    close = sorted((k for k in profiles if k not in all_closed), key=lambda k: hinge_bounds[k])[:3]
    selected.update(close)
    report = {"path": str(Path(__file__).resolve()), "command": [sys.executable, "-B", "-I", "-X", "utf8", str(Path(__file__).resolve())],
              "exit_code": 0, "script_sha256": digest(Path(__file__)), "hosted_sha256": result_hash,
              "input_sha256": {str(path): expected for path,expected in INPUTS.items()},
              "shape_order": SHAPES, "prime_order": PRIMES, "anchors": {name: {"caps": [[str(a),str(b)] for a,b in cap],
              "finite": str(finite), "tail": str(tail)} for name,(cap,finite,tail) in anchors.items()},
              "hosted": describe(raw,old,grid,hosted), "atom": describe(pointwise,old,grid,atom_bounds),
              "hinge": describe(convex,old,grid,hinge_bounds), "new_over_hosted_and_prior": sorted(extra),
              "closest_unexcluded": close, "witnesses": {"".join(map(str,k)): traces[k] for k in sorted(selected)}}
    print(json.dumps({key: {a:b for a,b in report[key].items() if a!="maximal"} for key in ("hosted","atom","hinge")}))
    if preview:
        print("PREVIEW pending remotely observed digest; no receipt written")
        return
    dest = ROOT / "astra-frontier.json"
    dest.write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(f"Result SHA256 {digest(dest)}")


if __name__ == "__main__":
    main(preview=sys.argv[1:] == ["--preview"])
