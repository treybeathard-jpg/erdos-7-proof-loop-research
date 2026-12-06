"""Combine later bare-prime inventory bounds with the audited two anchors."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import ceil, floor
from pathlib import Path
import runpy
import sys


root = Path(__file__).resolve().parent
archive = root.parent / "private-root-balance"
comparison = runpy.run_path(str(root / "compare.py"))
for filename, wanted in comparison["PINS"].items():
    assert sha256((archive / filename).read_bytes()).hexdigest() == wanted


def pinned(name, wanted):
    data = (root / name).read_bytes()
    assert sha256(data).hexdigest() == wanted
    return json.loads(data)


later = pinned("later-bare-primes.json", "f366b9b1b4a59690d3a4c7cf1205a7bcbc563742904698ea75009d98fe37d397")
mask_receipt = pinned("three-bare-19.json", "8ad950f30399cf3ead3d955d176771ca34eb7aa4a2a89d7847ffdbEE251343e1".lower())
masks = F(mask_receipt["mask_221"]), F(mask_receipt["mask_187"])
assert masks == (F(5,221),F(5,187))
core = runpy.run_path(str(archive/"check_s4_saturated_rolling.py"))
ordinary = comparison["ordinary"]
settings = json.loads((archive/"s4-k4-late-refined.json").read_bytes())
sched = {p:F(settings["stages"].get(str(p),settings["default"])) for p in core["primes_through"](16000) if p>=19}
targets = {(23,2),(29,0),(31,0)}
scale, unit = 10**24, core["UNIT"]


def clipped_law(p, caps, density):
    f,g = caps
    law = (1-density*f,density*(f-g/p**2),*(density*g*F(p-1,p**d) for d in (3,4)),density*g/p**4)
    assert min(law)>0 and sum(law)==1
    return law


def lower_baselines(stages):
    boundary = max(2,*(ceil(1+delta/(4*(f+g/p**2))) for p,delta,(f,g) in stages))
    table = dict.fromkeys(core["smooth_states"](boundary,2),0)
    slope,intercept = 0,0
    base = {}
    for p,delta,(f,g) in reversed(stages):
        second = g/p**2
        full = 1/(1-delta)
        word = 4*(f+second)
        base[p] = F(min(unit,max(0,table[1])),unit)
        beta = 1-base[p]
        updated = {}
        for n in table:
            current = word*(n-1)
            kappa = 1/(1-min(delta,current))
            v2,v3 = (table[i] if i<boundary else slope*i+intercept for i in (2*n,3*n))
            gain = (f-second)*v2+second*v3-f*table[n]
            joint = max(kappa*gain,full*gain-(full-kappa)*unit*beta/full)
            updated[n] = floor(table[n]+unit*beta*full*max(0,current-delta)+joint)
        linear = unit*beta*full*word
        slope = floor(slope*(1+full*(f+second))+linear)
        intercept = floor(intercept-linear-unit*beta*full*delta)
        table = updated
    base[17] = F(min(unit,max(0,table[1])),unit)
    return base


def savings(anchor, stages, baseline, minimal):
    width = {p:4*(f+g/(p*(p-1))) for p,_,(f,g) in stages}
    boundary = ceil(max(1+d/width[p] for p,d,_ in stages))+2
    masses,head,earned = {1:scale},0,0
    for p,delta,caps in stages:
        word = width[p]
        cut = 1+delta/word
        full = 1/(1-delta)
        available = (anchor-1)*head+sum(v*max(0,min((anchor-1)*m,anchor*m-cut)) for m,v in masses.items())
        earned += floor(available*word*full*(1-baseline[p]))
        full_law = clipped_law(p,caps,full)
        next_head = floor(head*sum(d*w for d,w in enumerate(full_law,1)))
        update = {}
        for m,v in masses.items():
            remaining = word*(anchor*m-1)
            law = full_law if remaining>=delta else clipped_law(p,caps,F(1) if minimal else 1/(1-remaining))
            for d,w in enumerate(law,1):
                part = v*w.numerator//w.denominator
                new_m = d*m
                if new_m>=boundary:
                    next_head+=part*new_m
                elif part:
                    update[new_m]=update.get(new_m,0)+part
        masses,head = update,next_head
    return F(earned,scale)


def two_anchor_bound(raw,stages,baseline,minimal):
    by_factor = {d:savings(d,stages,baseline,minimal) for d in (2,3,4,5)}
    change = sum(mask*sum(by_factor[d]*w for d,w in enumerate(clipped_law(p,ordinary(p),F(1))[1:],2))
                 for p,mask in zip((11,13),masks))
    return raw-change


# Reproduce the known 19 variant before changing a later axis.
known = [(p,F(19,71) if p==19 else d,(F(9,142),F(171,142)) if p==19 else ordinary(p)) for p,d in sched.items()]
low = lower_baselines(known)
assert 1-low[17] == F(mask_receipt["beta17"])
known_target = next(r for r in mask_receipt["results"] if r["kernel"]=="one" and not r["integer_hinge"])
assert two_anchor_bound(F(mask_receipt["raw_upper"]),known,low,True) == F(known_target["upper_both_counts_four"])

results = []
for row in later["results"]:
    q,b = row["prime"],row["bare_at_most"]
    if row["bare17_at_most"]!=4 or (q,b) not in targets:
        continue
    gamma = F(row["gamma"])
    stages = [(p,F(row["threshold"]) if p==q else d,(gamma/q,gamma) if p==q else ordinary(p)) for p,d in sched.items()]
    baseline = lower_baselines(stages)
    raw = F(row["bound"])
    beta = 1-baseline[17]
    missing = {17*p:raw-beta*ordinary(17)[0]*ordinary(p)[0]+F(8,unit) for p in (11,13)}
    conservative = two_anchor_bound(raw,stages,baseline,True)
    normalized = two_anchor_bound(raw,stages,baseline,False)
    result = {"prime":q,"bare_at_most":b,"raw_upper":str(raw),
              "missing_slot_uppers":{str(d):str(u) for d,u in missing.items()},
              "minimum_kernel_upper":str(conservative),"normalized_kernel_upper":str(normalized),
              "strict_in_every_mixed_slot_branch":max(normalized,*missing.values())<1}
    results.append(result)
    print(q,b,result["strict_in_every_mixed_slot_branch"],str(max(normalized,*missing.values())),flush=True)

assert {(r["prime"],r["bare_at_most"]) for r in results}==targets
record = {"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
          "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],"exit_code":0,
          "known_19_control_exact":True,"cases":results}
(root/"later-bare-anchors.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf-8")
