"""Directed comparison with a digit-balanced 11 starter under a 121 phase hypothesis."""

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import platform
import runpy


UNIT = 10**22
CORE_SHA = "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
HELPER_SHA = "97a89e2c04eb69f0942f3dc23290b59ccc291a0efef0df700948f3a1a3b40cd7"
PURE_SHA = "23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794"


def pin(path, sha):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return data


def literal_control():
    # Within digit 0, use disjoint blocks at each depth and leave an
    # untouched sibling at depth two to test the cylinder cap directly.
    for height in (1, 2, 3, 4, 5):
        period = 11**height
        optional = [(121, 0)] if height >= 2 else []
        stem = 11
        for e in range(3, height+1):
            optional += [(11**e,stem+d*11**(e-1)) for d in range(4)]
            stem += 4*11**(e-1)
        survivors = [n for n in range(0,period,11) if all(n%m != a for m,a in optional)]
        expected_loss = F(1,11) if height >= 2 else F(0)
        expected_loss += sum(F(4,11**(e-1)) for e in range(3,height+1))
        relative = F(len(survivors),period//11)
        assert relative == 1-expected_loss >= F(48,55)
        if height >= 2:
            sample = F(sum(n%121==33 for n in survivors),7*len(survivors))
            assert sample <= F(605,336)/121
    # Two square residues in the same digit violate the proposed upper on the
    # mass of an untouched depth-two cylinder under a digit-uniform law.
    survivors = [n for n in range(0,11**3,11) if n%121 not in (0,11) and n not in {22+d*121 for d in range(4)}]
    bad = F(sum(n%121==33 for n in survivors),7*len(survivors))
    assert bad > F(605,336)/121
    return str(bad)


def capped_root_expectation(late,gamma,u1):
    # Directed continuation values have the same affine behavior at and above
    # the boundary. Every included probability is nonnegative.
    cost = late["upper"]
    boundary = max(3,len(cost))
    slope,intercept = late["high_slope"],late["high_intercept"]
    assert F(0) < gamma/11**2 < u1 < 1
    finite = (1-u1)*cost[1]+(u1-gamma/11**2)*cost[2]
    finite += sum(gamma*10/11**k*cost[k] for k in range(3,boundary))
    m = gamma/11**(boundary-1)
    affine = m*(slope*(boundary+F(1,10))+intercept)
    return finite+affine


def main():
    parser = argparse.ArgumentParser()
    for key in ("core","schedule","helpers","pure17"):
        parser.add_argument(key,type=Path)
    args = parser.parse_args()
    pin(args.core,CORE_SHA)
    pin(args.helpers,HELPER_SHA)
    schedule=json.loads(pin(args.schedule,SCHEDULE_SHA))
    archive=next(row for row in map(json.loads,pin(args.pure17,PURE_SHA).splitlines()) if row.get("case")=="bare17_at_most_3")
    assert F(schedule["stages"]["13"]) == F(schedule["stages"]["17"]) == 0
    negative = literal_control()
    core=runpy.run_path(str(args.core))
    helpers=runpy.run_path(str(args.helpers))
    d17=F(archive["D_17"])
    shared=core["centered_backward"].__globals__
    shared["denominator"]=lambda p,k:d17 if p==17 else F(p-5)
    stages=[(p,F(schedule["stages"].get(str(p),schedule["default"]))) for p in core["primes_through"](16_000) if p>=13]
    late=helpers["capture_tables"](core["centered_backward"],stages)
    old_gamma=F(5,3)
    old_prefix=F(helpers["ceil"](capped_root_expectation(late,old_gamma,old_gamma/11)),UNIT)
    assert old_prefix == F(archive["rolling_prefix"])
    gamma=F(605,336)
    first=F(1,7)
    prefix=F(helpers["ceil"](capped_root_expectation(late,gamma,first)),UNIT)
    rho=gamma/old_gamma
    assert rho==F(121,112) and 1-first<=rho*(1-old_gamma/11)
    assert first-gamma/11**2<=rho*(old_gamma/11-old_gamma/11**2)
    mean=1+first+gamma/110
    cube=1+7*first+gamma*(F(826,1000)-F(7,11))
    old_cube=F(713,300)
    assert mean<F(7,6) and cube<old_cube
    finite=F(archive["finite_suffix"])*rho
    analytic=F(archive["analytic_tail"])*cube/old_cube
    total=prefix+finite+analytic
    print(json.dumps({
        "system":platform.system(),"python":platform.python_version(),
        "checker_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "core_sha256":CORE_SHA,"schedule_sha256":SCHEDULE_SHA,"helpers_sha256":HELPER_SHA,
        "pure17_receipt_sha256":PURE_SHA,"assumed_local_pure_loss_upper":"7/55",
        "negative_control_with_two_square_classes":negative,
        "first_digit_cap":str(first),"deep_cylinder_multiplier":str(gamma),
        "first_moment":str(mean),"third_moment":str(cube),
        "original_prefix_exactly_reproduced":str(old_prefix),"balanced_prefix_upper":str(prefix),
        "finite_suffix_density_ratio":str(rho),"finite_suffix_upper":str(finite),
        "analytic_tail_moment_ratio":str(cube/old_cube),"analytic_tail_upper":str(analytic),
        "upper":str(total),"decimal":float(total),"strict":total<1,
    },indent=2,sort_keys=True))


if __name__=="__main__":
    main()
