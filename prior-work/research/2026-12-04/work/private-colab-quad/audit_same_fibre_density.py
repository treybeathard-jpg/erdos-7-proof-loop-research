from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import random

ARCHIVE = Path(r"C:\Users\researcher\Documents\Codex\2026-12-03\x20-look-at-obsidian-think-deeply\outputs\S13-forward-interval-Colab.json")
QUAD = Path(r"C:\Users\researcher\Documents\Codex\2026-12-04\decide-the-best-host-operating-system\work\private-colab-quad")
PRICES = QUAD / "s13-shared-prime-load.json"
SCRIPT = QUAD / "check_same_fibre_prime_density.py"
RESULT = QUAD / "same-fibre-prime-density.json"

def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    assert sha(ARCHIVE) == "da5e3fcf99c27f58420339f09f6f17d6c415cf8c70d94d83bb1eead9f70412ce"
    assert sha(PRICES) == "45fb674d3cbef55e9e359e2a641aacdac7ac836b7ec31ed865a9ba4a3a2dd558"
    assert sha(SCRIPT) == "84cc40b24e48c61603880b4bf5bf314eac27acabed9666e9355f586e7b114209"
    assert sha(RESULT) == "48f7c359e685a8b314779c2053cb211b940d3c5cb68f59d7ce1e1bcb96c87e5f"

    summary = json.loads(ARCHIVE.read_text(encoding="utf-8"))["summary"]
    prices = json.loads(PRICES.read_text(encoding="utf-8"))
    ref = json.loads(RESULT.read_text(encoding="utf-8"))

    scale = int(summary["scale"])
    baseline = F(summary["ladder"])
    dual = F(prices["sum_prices_upper"])
    assert F(prices["s13_background"]) == baseline

    savings = F(1, 3)
    rec = F(summary["sat_plus_fixed"])
    for p, ax in summary["edges_and_vertices"].items():
        lows = [F(int(e[0]), scale) for e in ax["edges_scaled"]]
        assert all(x > 0 for x in lows)
        pay = F(ax["payment_from_sat"])
        gain = pay + sum(lows)
        assert gain >= 0
        savings += gain
        rec += pay
    assert rec == baseline
    assert str(baseline) == ref["baseline"]
    assert str(dual) == ref["dual"]
    assert str(savings) == ref["savings_coefficient"]

    heads = [
        ("no_original_3", F(5, 6), F(1)),
        ("original_3_and_no_effective_9", F(11, 18), F(2, 3)),
        ("ordinary_head_control", F(1, 2), F(2, 3)),
    ]
    idx = 0
    for name, lam_lo, usable in heads:
        rho = F(1) / (2 * lam_lo)
        b_rho = baseline - (1 - rho) * savings
        for k in (1, 2, 3):
            assert k * dual < 1
            at_all_good = b_rho + k * dual * (1 + usable * rho)
            dens = (1 - at_all_good) / (1 - k * dual)
            ppm = (10**6 * dens).__floor__()
            row = ref["rows"][idx]
            assert row["head"] == name
            assert row["witness_labels"] == k + 1
            assert row["background"] == str(b_rho)
            assert row["all_good_total"] == str(at_all_good)
            assert row["density_lower"] == str(dens)
            assert row["positive"] == (dens > 0)
            assert row["density_floor_ppm"] == ppm
            if dens > 0:
                print(f"  PASS {name:30s} k+1={k+1}: density >= {float(dens)*100:.4f}% ({ppm} ppm)")
            idx += 1
    assert idx == len(ref["rows"])
    print(f"ALL {idx} ROWS MATCH same-fibre-prime-density.json BIT-FOR-BIT!")
    print("audit_script_sha256 =", sha(Path(__file__)))

if __name__ == "__main__":
    main()
