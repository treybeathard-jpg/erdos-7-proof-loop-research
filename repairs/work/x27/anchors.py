"""Exact old-cylinder and fresh-tower bounds for the five reported first-5 cores."""
from fractions import Fraction
from itertools import product
from math import prod
import json
import platform

CASES = {
    "X27": (27027, 1581, 4656), "X49": (14553, 855, 3011),
    "X81": (6237, 374, 1352), "X189": (2079, 130, 471), "X297": (2079, 126, 475),
}


def factors(n):
    items = []
    for p in (3, 7, 11, 13):
        a = 0
        while n % p == 0:
            a += 1
            n //= p
        if a:
            items.append((p, a))
    assert n == 1
    return items


def ternary_signatures(a, padded):
    N = 3**a
    masks = {tuple(t for t in range(N) if t % 3)}
    for j in range(2, a + 1):
        modulus = 3**j
        next_masks = set()
        for live in masks:
            for residue in range(modulus):
                rest = tuple(t for t in live if t % modulus != residue)
                if not padded or len(live) - len(rest) == N // modulus:
                    next_masks.add(rest)
        masks = next_masks
    signatures = set()
    for live in masks:
        signatures.add(tuple(tuple(max(sum(t % (3**j) == r for t in live)
            for r in range(digit, 3**j, 3)) for digit in range(3)) for j in range(1, a + 1)))
    return sorted(signatures)


def fresh_factors(M, k):
    primes = [p for p in (13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53) if M % p][:k]
    rates = [Fraction(1, p-2) for p in primes]
    return primes, prod(1+r for r in rates)-1, sum(rates)


def evaluate(M, U, original_h, anchor_primes, padded):
    parts = factors(M)
    a = parts[0][1]
    axes = parts[1:]
    ds = []
    for powers in product(*(range(n+1) for _, n in parts)):
        d = prod(p**j for (p, _), j in zip(parts, powers))
        ds.append((d, powers[0], powers[1:]))
    anchors = {p**j for p, n in parts for j in range(1, n+1)}
    anchors.update(3*p for p in anchor_primes)
    choices = []
    for p, n in axes:
        assert n <= 2
        # Root 0 is deleted. For n=2 the pure square deletes one child of root 1.
        # Representatives for a conditional 3p row are redundant, a clean root,
        # or the partially occupied root 1. A redundant choice deletes zero more.
        penalties = [p**(n-1)] + ([p-1] if n==2 else [])
        choices.append([(0,0)] + ([(t,w) for t in (1,2) for w in penalties] if p in anchor_primes else []))
    maxB, minH, max_ratio, states = 0, M, Fraction(), 0
    witness = None
    for config in product(*choices):
        weights = {}
        for _, _, exterior in ds:
            if exterior in weights:
                continue
            weights[exterior] = [prod(p**(n-k) if k else
                p**n - (p**n-1)//(p-1) - (cost if t==digit else 0)
                for (p,n), k, (t,cost) in zip(axes, exterior, config)) for digit in range(3)]
        for sig in signatures[(a,padded)]:
            caps = {}
            for d,j,ext in ds:
                w = weights[ext]
                if j:
                    caps[d] = max(x*y for x,y in zip(sig[j-1],w))
                else:
                    caps[d] = sum(x*y for x,y in zip(sig[0],w))
            B = M-caps[1]+sum(c for d,c in caps.items() if d!=1 and d not in anchors)
            h = max(original_h, M-U-B)
            T = sum(min(h,c) for c in caps.values())
            ratio = Fraction(T,h)
            if ratio > max_ratio:
                max_ratio, witness = ratio, dict(config=config,signature=sig,h=h,T=T,B=B)
            maxB, minH = max(maxB,B), min(minH,h)
            states += 1
    bounds = {}
    for k in range(1,9):
        primes, composite, singleton = fresh_factors(M,k)
        cap = max_ratio*composite-singleton
        bounds[str(k)] = dict(primes=primes,upper=str(cap),excluded=cap<1)
    return dict(B=maxB,h=minH,states=states,ratio=str(max_ratio),worst=witness,fresh=bounds)


def prime_caps_test():
    for M in (21,63,2079,6237,14553,27027):
        ps = factors(M)
        live = [x for x in range(M) if all(x%p for p,_ in ps)]
        for d in range(1,M+1):
            if M%d: continue
            counts=[0]*d
            for x in live: counts[x%d]+=1
            cap=Fraction(M,d)*prod(Fraction(p-1,p) for p,_ in ps if d%p)
            assert cap==max(counts)
    assert fresh_factors(27027,0)[1:] == (0,0)


if __name__ == "__main__":
    prime_caps_test()
    signatures = {(a,True):ternary_signatures(a, True) for a in (3,4)}
    signatures[(3,False)] = ternary_signatures(3,False)
    baseline=evaluate(27027,1581,4656,(7,),False)
    assert baseline["B"] == 20790, baseline
    result={"baseline_X27":baseline["B"],"cases":{}}
    for name,(M,U,h) in CASES.items():
        options=[(),(7,),tuple(p for p,n in factors(M) if p!=3)]
        if name=="X27": options.extend([(7,11),(7,13)])
        result["cases"][name] = {",".join(map(str,axes)) or "pure":evaluate(M,U,h,axes,True) for axes in options}
    print("RUNTIME", platform.system(), platform.python_version(),flush=True)
    print("RESULT",json.dumps(result,sort_keys=True),flush=True)
