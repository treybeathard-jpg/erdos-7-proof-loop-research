"""Portable numerical entry points. Python 3.11+ standard library."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
OLD=ROOT/"research/2026-12-03/outputs"
NEW=ROOT/"research/2026-12-04/work/private-colab-quad"
def read(path):
    return json.loads(path.read_bytes().decode("utf-8-sig"))
def execute(script,args=()):
    with tempfile.TemporaryDirectory() as cwd:
        proc=subprocess.run([sys.executable,"-B","-I","-X","utf8",str(script),*map(str,args)],
                            cwd=cwd,check=True,capture_output=True,text=True,encoding="utf-8")
    return proc.stdout
def printed(raw, prefix):
    return json.loads(next(line[len(prefix):] for line in raw.splitlines() if line.startswith(prefix)))
def quick():
    arc=OLD/"S13-forward-interval-Colab.json"
    assert sha256(arc.read_bytes()).hexdigest()=="da5e3fcf99c27f58420339f09f6f17d6c415cf8c70d94d83bb1eead9f70412ce"
    forward=runpy.run_path(str(NEW/"check_same_fibre_prime_density.py"))["calculate"]
    prices=read(NEW/"s13-shared-prime-load.json")
    result=forward(read(arc)["summary"],prices)
    assert result==read(NEW/"same-fibre-prime-density.json")
    audit_file=NEW/"audit_same_fibre_density.py"
    assert sha256(audit_file.read_bytes()).hexdigest()=="250056bc44193edfd33844f254045ee6018291cf80a27f599f90e1ff185bf452"
    audit=runpy.run_path(str(audit_file))["main"]
    audit.__globals__.update(ARCHIVE=arc,QUAD=NEW,PRICES=NEW/"s13-shared-prime-load.json",
                             SCRIPT=NEW/"check_same_fibre_prime_density.py",RESULT=NEW/"same-fibre-prime-density.json")
    audit()
    schedule=runpy.run_path(str(OLD/"check_s13_forward_interval.py"))
    backward=runpy.run_path(str(NEW/"check_collision_backward.py"))["check"](schedule)
    expected=printed((NEW/"same-fibre-backward-colab.log").read_text(encoding="utf-8-sig"),"RESULT ")
    assert json.loads(json.dumps(backward))==expected
    for label,row in backward["density_by_head"].items():
        print(label, row["floor_ppm"],"parts per million of live fibres (lower bound)")
    # Tighter two-digit calculation, using only the archived backward endpoints.
    b=F(backward["background_backward"])
    t=F(backward["saving"])
    s=F(backward["dual"])
    sp=s-F(backward["discount_without_35"])
    defect_density=(1-b+F(8,135)-sp-(3*s-sp)/3)/(1-sp)
    live_mass_upper=(t+(3*s-sp)/3)/(2*(1-b+t-sp))
    assert defect_density>F(4644,10**6) and live_mass_upper<F(89,162)
    print("Two-digit calculation: defective five-phase head lower density",str(defect_density))
    print("No shared pair: upper bound on live mass",str(live_mass_upper))
    print("Finite geometry controls",result["geometry"])
def ranks():
    for n,script,args,filename in [
        (21,"check_bare3_absent_rank21.py",[],"Bare3-absent-rank21.json"),
        (45,"check_bare_small_absent_rank.py",[OLD/"Bare-small-absent-rank45.json"],"Bare-small-absent-rank45.json"),
        (85,"check_bare_small_absent_rank.py",[OLD/"Bare-small-absent-rank85.json"],"Bare-small-absent-rank85.json")]:
        r=json.loads(execute(OLD/script,args))
        assert r==read(OLD/filename) and F(r["root_upper"])<1
        print(n,r["root_upper"])
def s13():
    raw=execute(OLD/"check_s13_forward_interval.py")
    actual=printed(raw,"SUMMARY ")
    saved=read(OLD/"S13-forward-interval-Colab.json")["summary"]
    assert {k:v for k,v in actual.items() if k!="runtimes"}=={k:v for k,v in saved.items() if k!="runtimes"}
    print("34 profiles, 32 edge intervals, 13 rational optima; exact total",actual["total"])
def backward():
    file=OLD/"scout_supermodular_three_mixed_cofactors.py"
    expected=OLD/"supermodular_three_mixed_cofactors_scout.json"
    assert sha256(file.read_bytes()).hexdigest()=="cdd773d9df4885d6bccaba033ce03e295a3c1d5aed95bacbf54ae4286b47db43"
    assert sha256(expected.read_bytes()).hexdigest()=="3a0356761fa81844038c59dcb6b83340fbe2f30baaa74d3d6c02e67356042b1c"
    entry=runpy.run_path(str(file))["main"]
    with tempfile.TemporaryDirectory() as directory:
        out=Path(directory)/"backward.json"
        entry.__globals__["OUT_JSON"]=out
        entry()
        assert read(out)==read(expected)
    print("Original backward S13, S14 and S22 exact outputs match the archived receipt.")
def six():
    raw=execute(NEW/"private-shared-prime-run.py")
    data=printed(raw,"CUTOFF ")
    original=read(NEW/"shared-prime-and-cutoff-receipt.json")["colab"]
    assert data==original["cutoff_record"] and printed(raw,"SUPPORT ")==original["matching"]
    print("240,000 cutoff; all 64 corners and three forward anchors;",data)
def verify():
    manifest=read(ROOT/"SHA256.json")
    for name,digest in manifest["files"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest()==digest,name
    print("Verified",len(manifest["files"]),"file hashes.")
if __name__=="__main__":
    commands={"quick":quick,"ranks":ranks,"s13":s13,"backward":backward,"six":six,"verify":verify}
    if len(sys.argv)!=2 or sys.argv[1] not in commands:
        raise SystemExit("Usage: python -B -I -X utf8 reproduce.py "+ "|".join(commands))
    commands[sys.argv[1]]()
