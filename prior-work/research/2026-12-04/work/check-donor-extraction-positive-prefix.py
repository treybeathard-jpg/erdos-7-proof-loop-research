"""Positive-inventory early rolling DP for the marked q=23,29,31,37 extraction."""

import argparse
from fractions import Fraction as F
import hashlib
from itertools import product
import json
from pathlib import Path
import platform
import runpy


UNIT = 10**22
CORE_SHA = "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
HELPER_SHA = "97a89e2c04eb69f0942f3dc23290b59ccc291a0efef0df700948f3a1a3b40cd7"
PURE_SHA = "23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794"
GRID_SHA = "c813d3217dc2eca0ccf8be7879364c113aacaba63a584c934fcdfe7bda0ef0bd"
Q37_SHA = "cbecb366d26e328a19996956fa8009dfe0c8940209998eb54a3f3182ba952ddd"
PREFIX = 16_000
BLOCK = (19, 23, 29, 31, 37)


def pin(path, sha):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return data


def direct_load(n, p, eta, special):
    ordinary = n - 1 - special
    assert ordinary >= 0
    # Marked earlier words retain all current exponents >= 2.
    return ordinary * 4 * eta / (p-1) + special * 4 * eta / (p*(p-1))


def marked_words(active13, exterior_count, p, n, extract):
    if not extract or p == 19 or not active13:
        return 0
    if n < 2**(exterior_count+1):
        # Auxiliary impossible states may use the ordinary bound.
        return 0
    return 2**exterior_count-1


def upper_block_tail(late, beta, deltas, helpers, extract):
    fallback = (late["upper"],late["high_slope"],late["high_intercept"])
    values = {(a,k):fallback for a in (False,True) for k in range(len(BLOCK)+1)}
    ceil = helpers["ceil"]
    evaluate = helpers["value"]
    positive = helpers["positive_geom"]
    for index,p in reversed(tuple(enumerate(BLOCK))):
        eta = F(p-1,p-5)
        delta = deltas[p]
        c = 1/(1-delta)
        beta_p = beta[p]
        allowance = UNIT*beta_p/c
        updated = {}
        for active13,k in product((False,True),range(index+1)):
            t0,s0,a0 = values[active13,k]
            t1,s1,a1 = values[active13,k+1]
            current = [0]*len(t0)
            for n in range(1,len(t0)):
                special = marked_words(active13,k,p,n,extract)
                a = direct_load(n,p,eta,special)
                if special:
                    assert a >= delta
                kappa = 1/(1-min(a,delta))
                base = evaluate(t0,s0,a0,n)
                gain = positive(t1,s1,a1,n,p,eta)-eta/p*base
                current[n] = ceil(
                    UNIT*beta_p*c*max(F(0),a-delta)
                    +base+max(kappa*gain,c*gain-(c-kappa)*allowance)
                )
            assert len(t0) >= 2**(k+int(active13))
            special = 2**k-1 if extract and p != 19 and active13 else 0
            assert direct_load(len(t0),p,eta,special) >= delta
            # Both the stage charge and continuation are affine above the same boundary.
            zero = 1-c*eta/p
            mean = 1+c*eta/(p-1)
            stage_slope = UNIT*beta_p*c*4*eta/(p-1)
            stage_constant = -UNIT*beta_p*c*delta-stage_slope*(1+special)+stage_slope*special/p
            slope = ceil(stage_slope+zero*s0+(mean-zero)*s1)
            intercept = ceil(stage_constant+zero*a0+(1-zero)*a1)
            updated[active13,k] = current,slope,intercept
        values = updated
    return values[False,0], values[True,0]


def upper17(tail, active13, b221, pure_cap, beta, helpers):
    t,s,a = tail
    eta = 1/(1-pure_cap)
    ceil, expectation = helpers["ceil"], helpers["full_geom"]
    values = [0]*len(t)
    special221 = int(active13)
    stage_slope = UNIT*beta*4*eta/16
    first221 = UNIT*beta*b221*eta/17
    deeper221 = stage_slope/17
    for n in range(1,len(t)):
        special = special221 if n>=2 else 0
        regular = n-1-special
        assert regular>=0
        load = stage_slope*regular+special*(first221+deeper221)
        values[n] = ceil(expectation(t,s,a,n,17,eta)+load)
    slope = ceil(s*(1+eta/16)+stage_slope)
    intercept = ceil(a-stage_slope*(1+special221)+special221*(first221+deeper221))
    return values,slope,intercept


def integrate(core_late, beta, deltas, cap17, helpers, extract, b221):
    false, true = upper_block_tail(core_late,beta,deltas,helpers,extract)
    false17 = upper17(false,False,b221,cap17,beta[17],helpers)
    true17 = upper17(true,True,b221,cap17,beta[17],helpers)
    t,s,a = helpers["build_upper13"](false17,true17,beta[13])
    return F(helpers["ceil"](helpers["full_geom"](t,s,a,1,11,F(5,3))),UNIT)


def main():
    parser = argparse.ArgumentParser()
    for key in ("core","schedule","helpers","pure17","hosted_grid","q37"):
        parser.add_argument(key,type=Path)
    args = parser.parse_args()
    pin(args.core,CORE_SHA)
    pin(args.helpers,HELPER_SHA)
    schedule = json.loads(pin(args.schedule,SCHEDULE_SHA))
    raw = next(row for row in map(json.loads,pin(args.pure17,PURE_SHA).splitlines()) if row.get("case")=="bare17_at_most_3")
    grid = json.loads(pin(args.hosted_grid,GRID_SHA))
    credit = json.loads(pin(args.q37,Q37_SHA))
    helpers = runpy.run_path(str(args.helpers))
    core = runpy.run_path(str(args.core))
    primes = core["primes_through"](300_000)
    stages = [(p,F(schedule["stages"].get(str(p),schedule["default"]))) for p in primes if p>=13]
    deltas = dict(stages)
    assert deltas[13] == deltas[17] == 0 and deltas[37] == F(1,4)
    beta = {p:1-F(v) for p,v in raw["directed_trace"]["first_axes"]}
    assert beta[37] == F(credit["beta37"])
    cap = F(raw["pure_union_cap"])
    late = helpers["capture_tables"](core["centered_backward"],[(p,d) for p,d in stages if 41<=p<=PREFIX])
    full = integrate(late,beta,deltas,cap,helpers,False,4)
    raw221 = integrate(late,beta,deltas,cap,helpers,False,3)
    extracted = integrate(late,beta,deltas,cap,helpers,True,3)
    suffix = F(raw["finite_suffix"])+F(raw["analytic_tail"])
    assert full+suffix == F(raw["total_upper"])
    hosted_control = next(
        row for row in grid["count_grid_75_cells"]
        if row["cap_name"]=="ordinary_pure17" and row["b221"]==3 and row["b2431"]==4
    )
    hosted221 = F(hosted_control["branch_native_upper"])
    assert abs(raw221+suffix-hosted221)<=F(3,UNIT)
    extra = F(credit["all_extraction_weight"])*(1-F(credit["simple_four_row_mass_floor"]))
    upper = extracted+suffix+extra
    assert upper < 1 and extracted<raw221
    assert abs(upper-F(credit["simple_strict_upper"]))<=F(100,UNIT)
    print(json.dumps({
        "system":platform.system(),"python":platform.python_version(),
        "checker_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "core_sha256":CORE_SHA,"schedule_sha256":SCHEDULE_SHA,"branch_helpers_sha256":HELPER_SHA,
        "pure17_sha256":PURE_SHA,"hosted_grid_sha256":GRID_SHA,"q37_sha256":Q37_SHA,
        "beta37":str(beta[37]),"raw_ordinary_total":str(full+suffix),
        "raw_three_221_total":str(raw221+suffix),
        "hosted_three_221_total":str(hosted221),
        "difference_from_hosted_three_221":str(raw221+suffix-hosted221),
        "positive_extracted_prefix":str(extracted),"scalar_suffix":str(suffix),
        "positive_masked_addition":str(extra),"strict_positive_inventory_total":str(upper),
        "difference_from_exact_algebraic_replay":str(upper-F(credit["simple_strict_upper"])),
        "hosted_schema_cells":len(grid["count_grid_75_cells"]),
    },indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
