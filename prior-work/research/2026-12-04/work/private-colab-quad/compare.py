"""Private exact finite comparison for the four-bare-17 donor branch."""
from fractions import Fraction as F
from itertools import product
import hashlib
import json
from pathlib import Path
import platform
import runpy
from types import FunctionType

PRIMES = (11, 13, 17, 19)
SHAPES = ((1, 1, 1, 1), (2, 1, 1), (2, 2), (3, 1), (4,))
SOURCE = Path(__file__).resolve().parent
UNIT = 10**22
CONTROL = F(2586034510858107796779, 2500000000000000000000)
PINS = {
    "check_s4_saturated_rolling.py": "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27",
    "check-donor-221-branch-native.py": "97a89e2c04eb69f0942f3dc23290b59ccc291a0efef0df700948f3a1a3b40cd7",
    "hosted-root-balance.py": "3594025c1ecd894b2134aa73cc595d630bb44b5a5664899463f058fd8b77daf3",
    "s4-k4-late-refined.json": "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a",
}


def ordinary(p):
    gamma = F(p - 1, p - 5)
    return gamma / p, gamma


def survival_vertices(p, shape):
    rows = tuple(F(p - c, p) for c in shape + (0,) * (p - 4 - len(shape)))
    loss = F(4, p * (p - 1))
    return sorted({tuple(sorted(v - loss if i == j else v for i, v in enumerate(rows)))
                   for j in range(len(rows))})


def vertex_scale(rows, first):
    prefix = F(0)
    candidates = []
    for i, share in enumerate(rows, 1):
        prefix += share
        candidates.append((1 - (len(rows) - i) * first) / prefix)
    return max(candidates)


def scale(p, shape, first):
    assert first >= F(1, p - 4)
    vertices = survival_vertices(p, shape)
    height = max(vertex_scale(v, first) for v in vertices)
    assert all(sum(min(first, height * x) for x in v) >= 1 for v in vertices)
    return p * height


def cube(p, pair):
    first, gamma = pair
    return 1 + 7 * first + gamma * (F(7*p*p - 2*p + 1, (p-1)**3) - F(7, p))


def rho(p, pair, c=F(1)):
    first, gamma = pair
    old_first, old_gamma = ordinary(p)
    assert 0 < gamma / p**2 < first < 1
    assert c*max(first,old_first) < 1
    return max((1 - c*first) / (1 - c*old_first),
               (first - gamma/p**2) / (old_first - old_gamma/p**2), gamma / old_gamma)


def proxy(p, pair):
    first, gamma = pair
    return (F(27, 10)*first + F(6, p*(p-1))*gamma + F(33, 5000)*rho(p, pair)
            + F(27, 10000)*cube(p, pair)/cube(p, ordinary(p)))


def candidate_pairs(p, shape, expanded=False):
    lo = F(1, p - 4)
    hi, _ = ordinary(p)
    interval = {lo + F(k, 20) * (hi - lo) for k in range(21)}
    if expanded:
        for rows in survival_vertices(p, shape):
            for i, v in enumerate(rows):
                larger = rows[i+1:]
                threshold = v / ((len(larger) + 1)*v + sum(rows[:i]))
                if lo <= threshold <= hi:
                    interval.add(threshold)
    return {ordinary(p), *((f, scale(p, shape, f)) for f in interval)}


def setup():
    for filename, digest in PINS.items():
        assert hashlib.sha256((SOURCE/filename).read_bytes()).hexdigest() == digest
    core = runpy.run_path(str(SOURCE/"check_s4_saturated_rolling.py"))
    helpers = runpy.run_path(str(SOURCE/"check-donor-221-branch-native.py"))
    rb = runpy.run_path(str(SOURCE/"hosted-root-balance.py"))
    schedule = json.loads((SOURCE/"s4-k4-late-refined.json").read_bytes())
    primes = core["primes_through"](rb["LIMIT"])
    stages = [(p, F(schedule["stages"].get(str(p), schedule["default"]))) for p in primes if p >= 13]
    delta = dict(stages)
    assert (delta[13], delta[17], delta[19]) == (0, 0, F(2, 7))
    late = helpers["capture_tables"](core["centered_backward"], [(p,d) for p,d in stages if 23 <= p <= rb["PREFIX"]])
    return rb, primes, stages, delta, late


def run():
    rb, primes, stages, delta, late = setup()
    tail_file = SOURCE/"result.json"
    finite_ord = F(67779094374704670901, UNIT)
    analytic_ord = F(27436700386428996043, UNIT)
    lookup19, lookup17, lookup13 = {}, {}, {}

    def prefix(pairs, cache=True):
        p11, p13, p17, p19 = pairs
        def compute(memo, key, before, prime, pair):
            if key in memo:
                return memo[key]
            state, _ = rb["stage"](before, prime, delta[prime], *pair)
            if cache:
                memo[key] = state
            return state
        st19 = compute(lookup19, p19, late, 19, p19)
        st17 = compute(lookup17, (p19,p17), st19, 17, p17)
        st13 = compute(lookup13, (p19,p17,p13), st17, 13, p13)
        tab, slope, intercept = (st13[x] for x in ("upper","high_slope","high_intercept"))
        first, gamma = p11
        return F(rb["ceil"]((1-first)*tab[1]+rb["positive"](tab,slope,intercept,1,11,first,gamma)), UNIT)

    def scaled_total(pairs, cache=True):
        mass_ratio, cube_ratio = F(1), F(1)
        for p, pair in zip(PRIMES, pairs):
            # Distortion at 19 is applied to the excess above the unit atom.
            c = 1/(1-delta.get(p,F(0)))
            mass_ratio *= rho(p,pair,c)
            cube_ratio *= (1+c*(cube(p,pair)-1))/(1+c*(cube(p,ordinary(p))-1))
        return prefix(pairs, cache)+finite_ord*mass_ratio+analytic_ord*cube_ratio

    def replay_suffix(pairs):
        original = rb["scalar_suffix"]
        caps = dict(zip(PRIMES, pairs))
        env = dict(original.__globals__, caps=lambda p,_: caps.get(p,ordinary(p)))
        fn = FunctionType(original.__code__,env)
        finite,tail = fn(primes,stages,())
        return prefix(pairs,False)+finite+tail,finite,tail

    ordinary_pairs=tuple(map(ordinary, PRIMES))
    assert scaled_total(ordinary_pairs) == CONTROL
    assert scale(11,SHAPES[2],F(166,1155)) == F(583,301)
    assert scale(19,SHAPES[0],F(1331,19950)) == F(2679,2000)
    opt={}
    for p,shape in product(PRIMES,SHAPES):
        # Keep the original no-reweighting choice for the largest cluster in the initial grid.
        grid = candidate_pairs(p,shape) - {ordinary(p)}
        opt[p,shape]=ordinary(p) if shape == (4,) else min(grid,key=lambda x:(proxy(p,x),x))
    rows={}
    keys=list(product(SHAPES,repeat=4))
    for shapes in keys:
        pairs=tuple(opt[p,s] for p,s in zip(PRIMES,shapes))
        bound=scaled_total(pairs)
        rows[shapes]={"shapes":shapes,"grid_bound":str(bound),"bound":bound,"caps":pairs}
    balanced=[r for sh,r in rows.items() if sh[-1]==SHAPES[0]]
    assert sum(r["bound"]<1 for r in balanced) >= 6
    assert all(rows[(SHAPES[0],SHAPES[0],s,SHAPES[0])]["bound"]<1 for s in SHAPES)
    assert rows[(SHAPES[0],SHAPES[1],SHAPES[0],SHAPES[0])]["bound"]<1
    prefix_open=sorted((r for r in rows.values() if r["bound"]>=1),key=lambda r:r["bound"])
    print("First grid complete, strict",len(rows)-len(prefix_open),flush=True)
    # Choose a fixed small frontier by exact distance from one. Maintain a single law per prime.
    for row in prefix_open[:12]:
        start_caps = row["caps"]
        best, best_caps = row["bound"], start_caps
        for axis,(p,shape) in enumerate(zip(PRIMES,row["shapes"])):
            candidates=candidate_pairs(p,shape,expanded=True)
            ordered=sorted(candidates,key=lambda x:(proxy(p,x), x))[:6]
            for pair in sorted({*ordered, ordinary(p), best_caps[axis]}):
                caps=best_caps[:axis]+(pair,)+best_caps[axis+1:]
                value=scaled_total(caps,False)
                if value<best:
                    best,best_caps=value,caps
        row.update(bound=best,caps=best_caps,retuned_bound=str(best))
        print("Retuned",row["shapes"],str(best),flush=True)
    finalists=sorted((r for r in prefix_open[:12] if r["bound"]>=1), key=lambda r:r["bound"])[:6]
    for row in finalists:
        exact,finite,tail=replay_suffix(row["caps"])
        if exact < row["bound"]:
            row["bound"]=exact
        row["replayed"]={"upper":str(exact),"finite_suffix":str(finite),"analytic_tail":str(tail)}
        print("Suffix replay",row["shapes"],str(exact),flush=True)
    controls={"ordinary":str(CONTROL),"balanced19_strict":sum(r["bound"]<1 for r in balanced)}
    result={"linux":platform.system(),"compiler":platform.python_version(),"controls":controls,
            "input_sha256s":PINS,"driver_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "records":[{**r,"bound":str(r["bound"]),"strict":r["bound"]<1,
                        "caps":[tuple(map(str,pair)) for pair in r["caps"]]} for r in rows.values()]}
    tail_file.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print("Result SHA256",hashlib.sha256(tail_file.read_bytes()).hexdigest(),flush=True)


if __name__ == "__main__":
    run()
