"""Count the numerical merger pairs forced by the pure-prime inventory."""

from hashlib import sha256
import json
from pathlib import Path
import sys


root = Path(__file__).resolve().parent
pins = {
    "replay-bare-19.json": "2f3ba76734ae1c92a8c593fa66524c8401f7149778b05d1085b236ca6400ba85",
    "later-bare-primes.json": "f366b9b1b4a59690d3a4c7cf1205a7bcbc563742904698ea75009d98fe37d397",
}
for name, wanted in pins.items():
    assert sha256((root / name).read_bytes()).hexdigest() == wanted

inventory = {(17, 3): 3, (17, 4): 3, (19, 3): 4, (19, 4): 3}
for row in json.loads((root / "later-bare-primes.json").read_bytes())["results"]:
    key = row["prime"], row["bare17_at_most"]
    if row["strict"]:
        inventory[key] = max(inventory.get(key, 0), 1 + row["bare_at_most"])

rows = []
for (prime, bound17), required in sorted(inventory.items()):
    if bound17 != 3:
        continue
    live = prime - (3 if prime == 17 else 4)
    general = inventory.get((prime, 4), 0)
    # A promotion at modulus 17 in the pullback can arise only from modulus 17p.
    promotions = 0 if prime == 17 else 4
    by_branch = max(0, live - (4//required) - promotions)
    by_universal = max(0, live - (4//general)) if general else 0
    overflow = max(by_branch, by_universal)
    pairs = (overflow + 3)//4
    rows.append({"prime": prime, "minimum_live_digits": live,
                 "bare_minimum_in_three_bare_17_branch": required,
                 "universal_bare_minimum": general,
                 "minimum_overflow_digits": overflow, "minimum_distinct_pair_labels": pairs})

assert [r["minimum_distinct_pair_labels"] for r in rows] == [4, 4, 5, 5, 6, 7, 8, 9, 9]
count = sum(r["minimum_distinct_pair_labels"] for r in rows)
assert count == 57
data = {"path": str(Path(__file__)), "sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "command": [sys.executable, "-B", "-I", "-X", "utf8", str(Path(__file__))],
        "exit_code": 0, "inputs": pins, "rows": rows, "minimum_distinct_pairs": count}
(root / "later-merger-inventory.json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")
print(f"{count} distinct modulus pairs across {len(rows)} primes")
