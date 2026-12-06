"""Compile the packet's original Lean sources into a new directory in import order."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("suite",choices=("current","lift","r3"))
parser.add_argument("--project",type=Path,required=True,help="prepared pinned Lake project")
parser.add_argument("--bin",type=Path,required=True,help="directory containing the pinned lean and leanchecker")
parser.add_argument("--jobs",type=int,default=2)
parser.add_argument("--output",type=Path,help="new directory for generated files")
opts=parser.parse_args()
suite=opts.suite
version="4.34.0" if suite=="current" else "4.33.1"
project=opts.project.resolve()
bin_dir=opts.bin.resolve()
lean=bin_dir/("lean.exe" if os.name=="nt" else "lean")
kernel=bin_dir/("leanchecker.exe" if os.name=="nt" else "leanchecker")
version_text=subprocess.check_output([lean,"--version"],text=True).strip()
assert re.search(r"version "+re.escape(version)+r"(?:\s|,|\))",version_text),version_text
manifest=json.loads((project/"lake-manifest.json").read_bytes())
mathlib=next(p for p in manifest["packages"] if p["name"]=="mathlib")
expected="5ed2965256430c3649e86755f9576b54eca72435" if suite=="current" else "0df444a360eaa60ab8c11dca51a86af692955474"
assert mathlib["rev"]==expected,(mathlib["rev"],expected)
deps=project/manifest.get("packagesDir",".lake/packages")
installed=subprocess.check_output(["git","--no-optional-locks","-C",str(deps/"mathlib"),"rev-parse","HEAD"],text=True).strip()
assert installed==expected,(installed,expected)
if suite!="current":
    fc_rev=subprocess.check_output(["git","--no-optional-locks","-C",str(project),"rev-parse","HEAD"],text=True).strip()
    assert fc_rev=="9097e2f90e66d2f6244209cb1c07f7120d17ec53",fc_rev
out=opts.output.resolve() if opts.output else Path(tempfile.mkdtemp(prefix="erdos7-lean-"))
out.mkdir(parents=True,exist_ok=True)
if any(out.iterdir()): raise SystemExit("Choose a new output directory, or omit --output.")
src=out/"src"
lib=out/"lib"
lib.mkdir()
base=ROOT/"lean"/("4.34" if suite=="current" else "4.33.1")
sources={}
if suite=="current" or suite=="lift":
    sources={f.stem:f for f in base.glob("*.lean") if f.name!="lakefile.lean"}
else:
    sources={f.stem:f for f in (base/"r3").glob("*.lean") if f.name!="OfficialR3.lean"}
    sources["OMAReductions.R_Erdos7_erdos_7_R3"]=base/"r3/OfficialR3.lean"
    for f in (base/"r3/backend").rglob("*.lean"):
        sources[".".join(f.relative_to(base/"r3/backend").with_suffix("").parts)]=f
graph={}
source_files={}
for mod,file in sources.items():
    relative=Path(*mod.split(".")).with_suffix(".lean")
    target=src/relative
    target.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(file,target)
    source_files[mod]=target
    imports=set()
    for line in file.read_text(encoding="utf-8-sig").splitlines():
        hit=re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([^/]+)",line)
        if hit: imports.update(hit.group(1).split("--")[0].split())
    graph[mod]=imports & sources.keys()
paths=[lib,project/".lake/build/lib/lean"]+[p/".lake/build/lib/lean" for p in deps.iterdir() if p.is_dir()]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p) for p in paths if p.is_dir()))
(out/"logs").mkdir()
def run(mod):
    olean=lib/Path(*mod.split(".")).with_suffix(".olean")
    olean.parent.mkdir(parents=True,exist_ok=True)
    cmd=[str(lean),"--trust=0","-o",str(olean),str(source_files[mod].relative_to(src))]
    rng=subprocess.run(cmd,cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/"logs"/(mod+".txt")).write_bytes(rng.stdout)
    if rng.returncode:
        raise RuntimeError(f"{mod} failed\n"+rng.stdout.decode("utf-8",errors="replace"))
    return {"source_sha256":hashlib.sha256(sources[mod].read_bytes()).hexdigest(),"exit_code":0}
remaining=set(sources)
finished={}
with ThreadPoolExecutor(max_workers=opts.jobs) as pool:
    active={}
    while remaining or active:
        for mod in sorted(remaining):
            if len(active)>=opts.jobs: break
            if graph[mod]<=finished.keys():
                active[pool.submit(run,mod)]=mod
                remaining.remove(mod)
        if not active: raise RuntimeError(f"Dependency cycle in {remaining}")
        done,_=wait(active,return_when=FIRST_COMPLETED)
        for job in done:
            mod=active.pop(job)
            finished[mod]=job.result()
            print(f"{len(finished)}/{len(sources)} {mod}",flush=True)
targets=({"current":["CRTOnsetMultiplicity","CRTSameFibreDensity","CRT3AdicBallNesting","CRTErdos7MasterTheorem",
                     "CRTSameFibreAllHeads","CRTPrimeGraphAsymptotic","Cap4S7TightClosure"],
          "lift":["S4ToFormalErdos7"],"r3":["R3H1Disproof"]})[suite]
for mod in targets:
    proc=subprocess.run([str(kernel),mod],env=env,cwd=src,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/"logs"/(mod+".kernel.txt")).write_bytes(proc.stdout)
    proc.check_returncode()
(out/"receipt.json").write_text(json.dumps({"suite":suite,"lean":version_text,"mathlib":expected,"sources":finished,
    "kernel_targets":targets,"kernel_exit_code":0},indent=2)+"\n",encoding="utf-8")
print(f"Rebuilt {len(finished)} sources. Kernel checks passed. Receipt: {out/'receipt.json'}")
