"""Enumerate canonical ordered anchor labels under rooted tree automorphisms."""
from itertools import product

DEPTHS=(1,1,2,3,4,1,1,2)  # exterior marker, then 3,9,27,81,21,33,63

def tree_reps(depths, base):
    states=[((),{})]
    for depth in depths:
        new=[]
        for labels,used in states:
            def descend(j,prefix,tables):
                if j==depth:
                    new.append((labels+(prefix,),tables))
                    return
                key=(j,prefix)
                n=tables.get(key,0)
                for digit in range(min(base,n+1)):
                    updated=tables
                    if digit==n:
                        updated=tables.copy()
                        updated[key]=n+1
                    descend(j+1,prefix+digit*base**j,updated)
            descend(0,0,used)
        states=new
    return [s[0] for s in states]

if __name__=="__main__":
    for d in range(1,len(DEPTHS)+1):
        print(d,len(tree_reps(DEPTHS[:d],3)))
    print(len(tree_reps((1,1,1),7)),len(tree_reps((1,1),11)))
