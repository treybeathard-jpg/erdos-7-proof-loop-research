"""q=37 robustness check for the physical masked extraction."""

import argparse
from fractions import Fraction as F
from functools import cache
import hashlib
from itertools import product
import json
from math import prod
from pathlib import Path
import platform


RAW_SHA = "23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794"
FIRST_SHA = "fad43c528a7036a93efc0b7a7aefc52bfad11f629077ee676774b3d21e6e8ca4"
SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
EARLIER = (19, 23, 29, 31)
TERM = 37


def pin(path, sha):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return data


def finite_control(thresholds):
    stages = (*EARLIER, TERM, 41)
    beta = F(7, 8)

    def law(p, gamma):
        return 1-gamma/p, gamma*F(p-1,p**2), gamma/p**2

    def backward(extract):
        @cache
        def continuation(index, n, active13, exteriors):
            if index == len(stages):
                return F(0)
            p = stages[index]
            eta = F(p-1,p-5)
            delta = thresholds[p]
            c = 1/(1-delta)
            a = F(4*(n-1),p-5)
            if extract and p == TERM and active13 and exteriors:
                a -= 4*eta/p*(2**exteriors-1)
                assert a >= delta
            rho = 1/(1-min(a,delta))
            children = [
                continuation(index+1,n*d,active13,exteriors+(d>=2)) for d in (1,2,3)
            ]

            def compare(multiplier):
                return sum(weight*reward for weight,reward in zip(law(p,multiplier*eta),children))

            return beta*c*max(F(0),a-delta) + max(compare(rho),compare(c)-(c-rho)*beta/c)

        early = [law(11,F(5,3)),law(13,F(3,2)),law(17,F(68,55))]
        return sum(
            prod(axis[d-1] for axis,d in zip(early,state)) * continuation(0,prod(state),state[1]>=2,0)
            for state in product((1,2,3),repeat=3)
        )

    u = [F(p-1,p*(p-5))/(1-thresholds[p]) for p in EARLIER]
    derived = 4*beta*F(36,37*32)/(1-thresholds[TERM])*F(3,26)*(prod(1+x for x in u)-1)
    direct = backward(False)-backward(True)
    assert direct == derived > 0
    return str(direct)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("pure17", type=Path)
    parser.add_argument("first", type=Path)
    parser.add_argument("schedule", type=Path)
    args = parser.parse_args()
    raw = next(
        row for row in (json.loads(line) for line in pin(args.pure17, RAW_SHA).splitlines())
        if row.get("case") == "bare17_at_most_3"
    )
    original = json.loads(pin(args.first, FIRST_SHA))
    schedule = json.loads(pin(args.schedule, SCHEDULE_SHA))
    thresholds = {p:F(schedule["stages"][str(p)]) for p in (13,17,*EARLIER,TERM,41)}
    assert thresholds[13] == thresholds[17] == 0
    assert all(1+F(p-5,4)*thresholds[p] == 2 for p in EARLIER)
    assert 1+F(TERM-5,4)*thresholds[TERM] == 3
    surviving_singleton = F(4,TERM-5)
    assert surviving_singleton < thresholds[TERM] == 2*surviving_singleton

    beta37 = 1-F(dict(raw["directed_trace"]["first_axes"])[TERM])
    earlier = [F(p-1,p*(p-5))/(1-thresholds[p]) for p in EARLIER]
    extra = 4*beta37*F(36,37*32)/(1-thresholds[TERM])*F(3,26)*(prod(1+u for u in earlier)-1)
    total = F(original["total_virtual_extraction"]) + extra
    initial = F(original["initial_upper_with_missing_221"])
    simple_floor = F(4,11)*F(3,55)
    sharp_floor = F(original["minimum_187_mass"])
    simple = initial-simple_floor*total
    sharp = initial-sharp_floor*total
    assert sharp < simple < 1 < initial-simple_floor*F(original["total_virtual_extraction"])
    print(json.dumps({
        "scope":"squarefree marked labels at q=23,29,31,37 and physical masked extraction",
        "system":platform.system(),"python":platform.python_version(),
        "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "schedule_sha256":SCHEDULE_SHA,"pure17_sha256":RAW_SHA,"first_extraction_sha256":FIRST_SHA,
        "beta37":str(beta37),"delta37":str(thresholds[37]),
        "retained_singleton_weight":str(surviving_singleton),
        "one_retained_singleton_is_insufficient":True,
        "two_retained_singletons_meet_threshold":True,
        "exact_finite_virtual_equality":finite_control(thresholds),
        "extra_stage37_weight":str(extra),"all_extraction_weight":str(total),
        "simple_four_row_mass_floor":str(simple_floor),"simple_strict_upper":str(simple),
        "sharp_strict_upper":str(sharp),"simple_decimal":float(simple),"sharp_decimal":float(sharp),
    },indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
