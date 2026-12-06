"""Private replay of live-mass rescaling and shared-prime collision density."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import random


def geometry_control():
    # Encode a phase by its name only. Equal phase names mean identical exterior residues.
    def extra_counts(h, layers):
        return tuple(max(0, len({
            phase for i, row in enumerate(layers) if row is not None
            for residue, phase in [row] if t % (3**i) == residue
        })-1) for t in range(3**h))

    def check(h, towers, deleted):
        n = 3**h
        live = [t for t in range(n) if all(t % 3**i != r for i,r in deleted)]
        usable = 2*n//3 if any(i==1 for i,r in deleted) else n
        for k in (1,2):
            good = [t for t in live if sum(row[t]>0 for row in towers)<=k]
            charge = sum(sum(row[t] for t in good) for row in towers)
            assert 2*charge <= k*(2*len(good)+usable)

    h = 2
    choices = [[None]+list(product(range(3**i), range(3))) for i in range(h+1)]
    profiles = sorted({extra_counts(h, layers) for layers in product(*choices)})
    heads = ([], [(1,0)], [(2,0)], [(1,0),(2,0)], [(1,0),(2,1)])
    configurations = 0
    for towers in combinations_with_replacement(profiles,3):
        for deleted in heads:
            check(h,towers,deleted)
            configurations += 1
    rng = random.Random(73461)
    for _ in range(1500):
        h = 4
        deleted = [(i,rng.randrange(3**i)) for i in range(1,h+1) if rng.randrange(2)]
        towers = [
            extra_counts(h, [None if rng.randrange(5)==0 else
                             (rng.randrange(3**i),rng.randrange(4)) for i in range(h+1)])
            for _ in range(rng.randrange(1,7))
        ]
        check(h,towers,deleted)
    return {"distinct_height2_profiles":len(profiles),"height2_cases":configurations,
            "extra_height4_controls":1500,"seed":73461}


def calculate(summary, prices):
    scale = int(summary["scale"])
    baseline = F(summary["ladder"])
    dual = F(prices["sum_prices_upper"])
    # Re-express each signed marginal objective as -sum(edge) plus a
    # homogeneous, nonnegative optimum (the old maximum plus sum(edge)).
    savings = F(1,3)
    recovered = F(summary["sat_plus_fixed"])
    for p, axis in summary["edges_and_vertices"].items():
        lower = [F(int(edge[0]),scale) for edge in axis["edges_scaled"]]
        assert min(lower)>0
        payment = F(axis["payment_from_sat"])
        gain = payment + sum(lower)
        assert gain >= 0
        savings += gain
        recovered += payment
    assert recovered == baseline and F(prices["s13_background"])==baseline
    rows = []
    for name,live_lower,usable in (
        ("no_original_3",F(5,6),F(1)),
        ("original_3_and_no_effective_9",F(11,18),F(2,3)),
        ("ordinary_head_control",F(1,2),F(2,3)),
    ):
        rho = 1/(2*live_lower)
        b = baseline-(1-rho)*savings
        for k in (1,2,3):
            assert k*dual<1
            at_all_good = b + k*dual*(1+usable*rho)
            density = (1-at_all_good)/(1-k*dual)
            rows.append({"head":name,"witness_labels":k+1,
                         "background":str(b),"all_good_total":str(at_all_good),
                         "density_lower":str(density),"positive":density>0,
                         "density_floor_ppm":(10**6*density).__floor__()})
    return {"baseline":str(baseline),"dual":str(dual),"savings_coefficient":str(savings),
            "rows":rows,"geometry":geometry_control()}


if __name__=="__main__":
    archive = Path("C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/outputs/S13-forward-interval-Colab.json")
    prices = Path(__file__).with_name("s13-shared-prime-load.json")
    assert sha256(archive.read_bytes()).hexdigest()=="da5e3fcf99c27f58420339f09f6f17d6c415cf8c70d94d83bb1eead9f70412ce"
    assert sha256(prices.read_bytes()).hexdigest()=="45fb674d3cbef55e9e359e2a641aacdac7ac836b7ec31ed865a9ba4a3a2dd558"
    print(json.dumps(calculate(json.loads(archive.read_bytes())["summary"],
                               json.loads(prices.read_bytes())),indent=2))
