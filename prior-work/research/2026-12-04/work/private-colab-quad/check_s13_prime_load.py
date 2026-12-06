"""Exact dual prices for total extra-phase load through each exterior prime."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import runpy


ROOT = Path("C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/outputs")
SCALE = 10**16


def pinned(name, expected):
    path = ROOT/name
    assert sha256(path.read_bytes()).hexdigest() == expected, name
    return path


def up(n):
    return -(-n.numerator*SCALE//n.denominator)


def main():
    source = pinned("check_s13_forward_interval.py", "9a64ab9a19c3a7e78d2e019239357735b5bd33acad128a9a1148cd4e09578b70")
    receipt = pinned("S13-forward-interval-Colab.json", "da5e3fcf99c27f58420339f09f6f17d6c415cf8c70d94d83bb1eead9f70412ce")
    schedule = runpy.run_path(str(source))
    summary = json.loads(receipt.read_bytes())["summary"]
    background = F(summary["ladder"])
    assert background + F(87,910) == F(summary["total"])
    caps = sorted(((schedule["first_cap"](p), p) for p in schedule["sieve"]()), reverse=True)
    assert schedule["LIMIT"] == 60000 and caps[0][1] == 5 and caps[1][1] == 7
    assert all(0 < c < 1 for c,p in caps)

    # Price every other prime at c^2/2. Give the largest prime weight a discount.
    a, b = caps[0][0], caps[1][0]
    largest_price = a*b-b*b/2
    for c,p in caps[1:]:
        assert c<=b and largest_price + c*c/2 >= a*c
    # Outside the sieve c<3/p. All outside weights lie below b.
    assert 3*F(1,60000) < b and largest_price > 0
    price_units = up(largest_price) + sum(up(c*c/2) for c,p in caps[1:])
    price_upper = F(price_units,SCALE) + F(9,2*60000)
    forced_load = (1-background)/price_upper
    floor_load = (forced_load*10**6).__floor__()
    # Each of three labels spends at most one unit of mean extra phases.
    # Cover all four patterns of divisibility by 5 and 7 with affine prices.
    assert [p for c,p in caps[:4]] == [5,7,11,13]
    c11, c13 = caps[2][0], caps[3][0]
    assert F(3,60000)<c13
    base = c11*c13
    price5 = a*c11-base
    price7 = a*b-base-price5
    assert price5>0 and price7>0 and base+price7 >= b*c11
    assert base+price5 == a*c11 and base+price5+price7 == a*b
    small_prime_load = (1-background-3*base)/(price5+price7)
    result = {
        "s13_checker_sha256": sha256(source.read_bytes()).hexdigest(),
        "s13_receipt_sha256": sha256(receipt.read_bytes()).hexdigest(),
        "prime_count": len(caps), "c5": str(a), "c7": str(b),
        "price5": str(largest_price), "sum_prices_upper": str(price_upper),
        "s13_background": str(background), "total_at_unit_load_upper": str(background+price_upper),
        "total_at_unit_load_ceiling_1e16": up(background+price_upper),
        "max_prime_load_lower": str(forced_load), "max_prime_load_floor_1e6": floor_load,
        "strictly_over_one": floor_load > 10**6,
        "three_label_base": str(base), "three_label_5_price": str(price5),
        "three_label_7_price": str(price7),
        "three_label_max_5_or_7_load_lower": str(small_prime_load),
        "three_label_max_5_or_7_load_floor_1e6": (10**6*small_prime_load).__floor__(),
    }
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
