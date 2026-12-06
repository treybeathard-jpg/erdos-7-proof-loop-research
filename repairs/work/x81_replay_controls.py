"""Exercise the all-orbit verifier on two deliberately corrupted inputs."""
from pathlib import Path
import json
import runpy

checker=Path(__file__).with_name("x81_all_orbits.py")
def reject_mutation(label, mutate, expected):
    scope=runpy.run_path(str(checker))
    state=scope["check"].__globals__
    mutate(state)
    try:
        scope["check"]()
    except ValueError as error:
        if str(error)!=expected: raise
        return {"control":label,"rejected":True,"reason":str(error)}
    raise RuntimeError(f"accepted a planted error: {label}")

def bad_anchor(state):
    state["ANCHORS"]=[(d,0 if d==9 else a) for d,a in state["ANCHORS"]]

def missing_type(state):
    generate=state["generators"]
    def incomplete():
        t,s,e=generate()
        del t[next(iter(t))]
        return t,s,e
    state["generators"]=incomplete

print(json.dumps([reject_mutation("changed mod-9 anchor",bad_anchor,"fixed old geometry"),
                  reject_mutation("one omitted ternary orbit",missing_type,"complete enumeration")]))
