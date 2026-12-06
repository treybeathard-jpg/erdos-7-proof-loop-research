"""Check every distributed source against its manifest and replay the closing examples."""
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent


def main():
    with (root / "SOURCE-SHA256.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    paths = {row["relative_path"] for row in rows}
    if len(paths) != len(rows):
        raise ValueError("Duplicate path in the manifest")
    for row in rows:
        path = root / row["relative_path"]
        if not path.resolve().is_relative_to(root):
            raise ValueError("Invalid manifest path")
        if hashlib.sha256(path.read_bytes()).hexdigest() != row["public_sha256"]:
            raise ValueError(f"Digest differs for {row['relative_path']}")
    raw = subprocess.check_output([sys.executable, "-B", "-I", "-X", "utf8", str(root / "closing_checks.py")])
    if json.loads(raw) != json.loads((root / "closing_checks.json").read_bytes()):
        raise ValueError("The closing checks differ from the released receipt")
    print(f"Verified {len(rows)} source files and reproduced both closing checks.")


if __name__ == "__main__":
    main()
