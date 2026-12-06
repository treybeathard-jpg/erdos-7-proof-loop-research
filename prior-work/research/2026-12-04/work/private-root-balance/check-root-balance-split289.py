"""Capacity-weighted 17 law for a (2,1) effective 289 split."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import platform
import runpy
import sys


P = 17
FIRST = F(64,827)
GAMMA = F(1156,827)
MAX2_DRIVER = "0e602d46228fefe3f989be5c1fc771c859d3b6c04cdee5a6d1504acd52adad6a"
MAX2_RECEIPT = "e1f6f24515d41fc576ce2710f60acdece18b26646e2c759958c2814dfe241239"


def physical_control(higher_rows):
    bare = {(P,r) for r in range(13,17)}
    # The fourth square is under a bare row and contributes no new deletion.
    square = {(P**2,r) for r in (0,17,1,13)}
    period=P**4
    rows=bare|square|higher_rows
    survivors=[n for n in range(period) if not any(n%m==a for m,a in rows)]
    roots=Counter(n%P for n in survivors)
    caps={r:min(F(64),F(68*n,P**3)) for r,n in roots.items()}
    cap_sum=sum(caps.values())
    assert set(roots)==set(range(13)) and cap_sum>=827
    weights={r:q/cap_sum for r,q in caps.items()}
    assert sum(weights.values())==1 and max(weights.values())<=FIRST
    checks=0
    for e in range(2,5):
        modulus=P**e
        for a,c in Counter(n%modulus for n in survivors).items():
            r=a%P
            assert weights[r]*F(c,roots[r])<=GAMMA/modulus
            checks+=1
    return checks, str(cap_sum)


def depth_roster(r, first_depth_two):
    rows={(P**3,r+first_depth_two*P+k*P**2) for k in range(4)}
    rows|={(P**4,r+first_depth_two*P+4*P**2+k*P**3) for k in range(4)}
    return rows


def main():
    folder=Path(__file__).resolve().parent
    baseline_file,out=map(Path,sys.argv[1:])
    assert sha256(baseline_file.read_bytes()).hexdigest()==MAX2_RECEIPT
    baseline=json.loads(baseline_file.read_bytes())
    max2_path=folder/"check-root-balance-max2-17.py"
    assert sha256(max2_path.read_bytes()).hexdigest()==MAX2_DRIVER
    setup=runpy.run_path(str(max2_path))
    pin=setup["pin"]
    driver=runpy.run_path(str(pin(folder,"hosted-root-balance.py",setup["DRIVER"])))
    core=runpy.run_path(str(pin(folder,"check_s4_saturated_rolling.py",setup["CORE"])))
    helpers=runpy.run_path(str(pin(folder,"check-donor-221-branch-native.py",setup["HELPER"])))
    schedule=json.loads(pin(folder,"s4-k4-late-refined.json",setup["SCHEDULE"]).read_bytes())
    assert F(schedule["stages"]["13"])==F(schedule["stages"]["17"])==0
    assert (11*64+60+64)-68*F(4,P*(P-1))==827
    # Three effective squares on a single digit violate the capacity sum even without later rows.
    assert 12*64+68*(1-F(3,P))==824<827
    rosters=[set(), depth_roster(0,2),depth_roster(1,1),depth_roster(5,1),depth_roster(13,0),depth_roster(0,0)]
    checked=[physical_control(r) for r in rosters]

    caps_globals=driver["prefix"].__globals__
    original_caps=caps_globals["caps"]
    primes=core["primes_through"](300_000)
    stages=[(p,F(schedule["stages"].get(str(p),schedule["default"]))) for p in primes if p>=13]
    late=helpers["capture_tables"](core["centered_backward"],[(p,d) for p,d in stages if 23<=p<=16_000])
    expected={row["label"]:row for row in baseline["results"]}
    results=[]
    for case,balanced in (("ordinary",()),("max2",(11,13,17)),("split_2_1",(11,13,17))):
        def caps(p,axes):
            if p==P and case=="split_2_1":
                return FIRST,GAMMA
            if p==P and case=="max2":
                return F(1,13),setup["CAP"]
            return original_caps(p,axes)

        caps_globals["caps"]=caps
        prefix,betas=driver["prefix"](late,dict(stages),balanced)
        finite,tail=driver["scalar_suffix"](primes,stages,balanced)
        upper=prefix+finite+tail
        if case in expected:
            control=expected[case]
            assert (prefix,finite,tail,upper)==tuple(F(control[k]) for k in ("rolling_prefix","finite_suffix","analytic_tail","upper"))
        row={"label":case,"early_betas":betas,"strict":upper<1,"upper":str(upper),
             "rolling_prefix":str(prefix),"finite_suffix":str(finite),"analytic_tail":str(tail),
             "first17_cap":str(caps(P,balanced)[0]),"deeper17_gamma":str(caps(P,balanced)[1])}
        results.append(row)
        print(json.dumps(row,sort_keys=True),flush=True)
    out.write_text(json.dumps({
        "system":platform.system(),"python":platform.python_version(),
        "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "max2_checker_sha256":MAX2_DRIVER,"max2_receipt_sha256":MAX2_RECEIPT,
        "literal_rosters":len(rosters),"deeper_cylinder_checks":sum(c for c,_ in checked),
        "literal_capacity_sums":[s for _,s in checked],"results":results,
    },sort_keys=True,indent=2)+"\n",encoding="utf-8")


if __name__ == "__main__":
    main()
