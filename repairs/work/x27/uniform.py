"""Independent exact upper check for the uniformly covered first-5-branch set."""
from itertools import product
from math import lcm
import json
import platform

heads = {
    "X27": (9,13,27,63,99), "X49": (9,27,49,63,99), "X81": (9,27,63,81,99),
    "X189": (9,27,63,99,189), "X297": (9,27,63,99,297),
}
known = dict(X27=1581,X49=855,X81=374,X189=130,X297=126)


def cylinder(length, period, residue):
    assert length%period == 0 and 0 <= residue < period
    return (((1<<length)-1)//((1<<period)-1)) << residue


def upper(head, surviving=False):
    M = lcm(3,7,11,21,33,*head)
    N = M//3
    # First singleton-3 row can be fixed to x=0 mod 3. Write x=3t.
    # The 7 and 11 coordinates in the third branch can each be translated to zero.
    target = cylinder(N,7,0) | cylinder(N,11,0)
    if surviving:
        # Uniform membership is monotone in every named exterior residue test.
        # An untouched root is therefore the cheapest place to delete a pure p
        # row. At p^2 put the additional deleted leaf in a second untouched root.
        # The restricted-growth representatives below never use these roots.
        for p in (7,11,13):
            if N%p==0:
                target &= ~cylinder(N,p,p-1)
                if N%(p*p)==0:
                    target &= ~cylinder(N,p*p,p-2)
    # Imposing the 21/33 branch cannot increase this upper bound. Its classes
    # can also be chosen to agree with the 7/11 rows on the chosen mod-3 slice.
    ext_list = []
    for d in head:
        ext=d
        while ext%3==0: ext//=3
        ext_list.append(ext)
    choices=[]
    for d,ext in zip(head,ext_list):
        tri=max(1,d//ext//3)
        if ext==1 or ext==13:
            digits=range(1)
        else:
            p=7 if ext%7==0 else 11
            assert ext in (p,p*p)
            # At most two exterior labels in addition to previously fixed root 0.
            # A square cylinder is the only depth-two label, so its higher digit
            # can be fixed to zero by a rooted permutation inside its own root.
            digits=range(1+sum(e%p==0 for e in ext_list))
        options=[]
        for r,b in product(range(tri),digits):
            residue=r + tri*(((b-r)*pow(tri,-1,ext))%ext) if ext>1 else r
            options.append((target & cylinder(N,tri*ext,residue),[r,b]))
        choices.append(options)
    best=-1
    cases=0
    witness=None
    for alt in product(*choices):
        a,b,c,d,e=alt
        count=(a[0]|b[0]|c[0]|d[0]|e[0]).bit_count()
        if count>best:
            best=count
            witness=[x[1] for x in alt]
        cases+=1
    return dict(M=M,U=best,assignments=cases,witness=witness)


if __name__=="__main__":
    for n in (3,9,21):
        for d in range(1,n+1):
            if n%d==0:
                for r in range(d):
                    assert cylinder(n,d,r)==sum(1<<i for i in range(r,n,d))
    out={name:upper(head) for name,head in heads.items()}
    assert {n:v["U"] for n,v in out.items()}==known,out
    print("RUNTIME",platform.system(),platform.python_version())
    live={name:upper(head, True) for name,head in heads.items()}
    print("RESULT",json.dumps({"unrestricted":out,"outside_old_exterior_powers":live},sort_keys=True))
