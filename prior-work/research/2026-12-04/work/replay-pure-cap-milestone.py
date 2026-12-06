"""Privately rebuild every local import from source on the pinned native Lean toolchain."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
incoming = Path.home() / ".gemini/antigravity-cli/brain/ae395af3-7140-4b55-9b0d-4b364eaedcb6/scratch"
binary = Path.home() / ".elan/toolchains/leanprover--lean4---v4.34.0/bin"
packages = Path.home() / "code/ProofLoop-V3/lean/.lake/packages"
target = "CRTPureCapBridge"
out = root / "work/private-pure-cap-replay"
out.mkdir(exist_ok=True)
sources = {}
for place in (root / "outputs", incoming):
    for path in place.glob("*.lean"):
        if path.stem in sources:
            assert path.read_bytes() == sources[path.stem].read_bytes()
        sources[path.stem] = path
assert sha256(sources[target].read_bytes()).hexdigest() == "09bdca48a3ac5efa6300c1c98c9ebb6fc0331c83c97623d2610a231d626419bc"

order = []
def visit(name, active):
    if name in order:
        return
    if name in active:
        raise RuntimeError(f"Cyclic source import: {name}")
    content = sources[name].read_bytes()
    # The submitted research files use ordinary, one-line Lean import commands.
    for line in content.decode("utf-8-sig").splitlines():
        imports = re.fullmatch(r"\s*(?:public\s+)?import\s+([\w. ]+)\s*", line)
        if imports is None:
            continue
        for dep in imports.group(1).split():
            if dep in sources:
                visit(dep, active | {name})
            elif dep.split(".")[0] not in {"Mathlib","Lean","Std","Init","Batteries"}:
                raise RuntimeError(f"Missing {dep} imported by {name}")
    (out / (name + ".lean")).write_bytes(content)
    order.append(name)

visit(target, set())
assert len(order) == 19, order
env = os.environ.copy()
libs = sorted(path for path in packages.glob("*/.lake/build/lib/lean") if path.is_dir())
env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [out, *libs])
records = {"grade":"native advisory", "toolchain":"4.34.0", "module_count":len(order),
           "source_order":order, "commands":[]}
def run(command, name, source):
    proc = subprocess.run(command, cwd=out, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=1800)
    log = out / (name + ".log")
    log.write_bytes(proc.stdout)
    records["commands"].append({"path":str(source), "sha256":sha256(source.read_bytes()).hexdigest(),
        "command":[str(x) for x in command], "cwd":str(out), "exit_code":proc.returncode,
        "output":str(log), "output_sha256":sha256(proc.stdout).hexdigest()})
    (out / "replay-receipt.json").write_text(json.dumps(records,indent=2),encoding="utf-8")
    print(name,proc.returncode,flush=True)
    if proc.returncode:
        raise RuntimeError(proc.stdout.decode("utf-8","replace")[-1500:])
    return proc.stdout.decode("utf-8","replace")

for name in order:
    output = run([binary/"lean.exe","--trust=0","-o",name+".olean",name+".lean"],
                 name, sources[name])
    if name == target:
        lists = re.findall(r"depends on axioms:\s*\[([^\]]+)\]",output)
        assert len(lists) == 10
        assert all({x.strip() for x in a.split(",")} <=
                   {"propext","Classical.choice","Quot.sound"} for a in lists)
run([binary/"leanchecker.exe",target], target+"-leanchecker",sources[target])
