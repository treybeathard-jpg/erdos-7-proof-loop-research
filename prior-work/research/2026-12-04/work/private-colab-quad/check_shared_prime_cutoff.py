"""Test disjoint prime supports on S13 and a separate 240k two-label cutoff."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory


def pairing_max(weights):
    values = sorted(weights, reverse=True)
    return sum(a * b for a, b in zip(values[::2], values[1::2]))


def exhaustive(weights):
    if len(weights) < 2:
        return 0
    a, *rest = weights
    return max(exhaustive(rest), max(
        a * b + exhaustive(rest[:i] + rest[i + 1:]) for i, b in enumerate(rest)
    ))


def support_test(s13, receipt):
    for size in range(8):
        for sample in combinations([1, 2, 3, 4, 5, 8, 13, 21], size):
            assert pairing_max(sample) == exhaustive(sample)
    primes = s13.sieve()
    caps = sorted(((s13.first_cap(p), p) for p in primes), reverse=True)
    assert all(0 < c < 1 for c, p in caps)
    limit = s13.LIMIT
    # Above limit, bare<=p/8, higher=1, delta=89/200. This gives cap<=3/p.
    assert limit == 60000 and F(1, (1-F(1,8)-F(1,8))*(1-F(89,200))) < 3
    prefix = caps[:100]
    assert len(prefix) % 2 == 0 and prefix[-1][0] > F(3, limit)
    top_sum = pairing_max([c for c, p in prefix])
    scale = 10**16
    def ceil_scaled(value):
        return -(-value.numerator * scale // value.denominator)
    # Integer rounding avoids a very large common denominator in the tail.
    finite_rest = F(sum(ceil_scaled(c*c/2) for c,p in caps[100:]), scale)
    infinite_rest = F(9, 2*limit)
    bound = top_sum + finite_rest + infinite_rest
    bg = F(receipt["summary"]["ladder"])
    assert bg + F(87,910) == F(receipt["summary"]["total"])
    print("SUPPORT " + json.dumps({
        "top_100_primes": [p for c,p in prefix],
        "top_pairs_cap_ceiling_1e16": ceil_scaled(top_sum),
        "finite_rest": str(finite_rest), "infinite_rest": str(infinite_rest),
        "matching_cap_ceiling_1e16": ceil_scaled(bound),
        "s13_background": str(bg), "total_ceiling_1e16": ceil_scaled(bg+bound),
        "strictly_excluded": bg + bound < 1,
    }), flush=True)


def simple_cutoff(cert, schedule):
    charge = schedule.mixed_cofactor_cap(55) + schedule.mixed_cofactor_cap(65)
    assert charge == F(31283,463320)
    for limit in (240000,480000):
        result = cert.certify_mixed_separation(limit=limit)
        assert result.envelope_verified_64_corners
        assert len(result.corner_bounds) == 64 and len(result.anchor_forward_checks) == 3
        delta = 1-result.b_occ-charge
        print("CUTOFF " + json.dumps({
            "prime_cutoff": limit, "background": str(result.b_occ),
            "charge": str(charge), "gap": str(delta), "eliminated": delta>0,
            "corners": len(result.corner_bounds), "forward_anchors": len(result.anchor_forward_checks),
        }), flush=True)
        if delta>0:
            break


def run_bundle(encoded):
    import base64
    import importlib
    import zlib
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name, (pin, data) in encoded.items():
            payload = zlib.decompress(base64.b64decode(data), wbits=31)
            assert sha256(payload).hexdigest() == pin
            (root/name).write_bytes(payload)
        sys.path.insert(0,tmp)
        support_test(importlib.import_module("check_s13_forward_interval"),
                     json.loads((root/"s13-receipt.json").read_bytes()))
        simple_cutoff(importlib.import_module("mixed_separation_certificate"),
                      importlib.import_module("schedule_and_caps"))
