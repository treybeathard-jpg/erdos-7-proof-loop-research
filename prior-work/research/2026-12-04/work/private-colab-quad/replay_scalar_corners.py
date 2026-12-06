"""Replay every corner of the frozen occupancy certificate in both directions."""

from hashlib import sha256
import importlib.util
import json
from itertools import product
from pathlib import Path
import sys
from time import perf_counter


ARCHIVE = Path(
    "C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/"
    "wave7/2026-12-03-mixed-separation/mixed_separation_certificate.py"
)
PINS = {
    "mixed_separation_certificate.py": "0b3e5b354840c9a7954228596de8005f3d1c391233da7cc5ef835a9f503aebb1",
    "schedule_and_caps.py": "dd0040d6d50bda443b94b408c1f9d0d2367cb0f2ab43eb4aac6c0226861a3830",
    "ternary_occupancy.py": "5a5f2555971db411707070578974c0472dfb467e776eddd0a8dda646efdf2f55",
}


def main():
    driver = Path(__file__).resolve()
    driver_sha = sha256(driver.read_bytes()).hexdigest()
    for name, expected in PINS.items():
        assert sha256(ARCHIVE.with_name(name).read_bytes()).hexdigest() == expected, name
    spec = importlib.util.spec_from_file_location("frozen_separation_certificate", ARCHIVE)
    certificate = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = certificate
    spec.loader.exec_module(certificate)
    start = perf_counter()
    archive = certificate.certify_mixed_separation()
    assert archive.envelope_verified_64_corners
    checks = []
    for bits in product((0, 1), repeat=len(certificate.S_PRIMES)):
        forward, _ = certificate.forward_corner_bound(bits, limit=archive.limit, scale=archive.scale)
        backward = archive.corner_bounds[bits]
        assert forward <= backward, (bits, forward, backward)
        checks.append((bits, forward, backward))
        if len(checks) % 16 == 0:
            print(f"{len(checks)}/64 exact corner replays", flush=True)
    report = {
        "path": str(driver),
        "command": [sys.executable, "-B", "-I", "-X", "utf8", str(driver)],
        "exit_code": 0,
        "sha256": driver_sha,
        "archive": str(ARCHIVE),
        "pinned_sources": PINS,
        "scope": "Exact forward versus backward rounded recurrences within the archived numerical model",
        "occupancy": str(archive.b_occ),
        "checks": [
            {
                "corner": "".join(map(str, bits)),
                "forward": str(forward),
                "backward": str(backward),
                "rounding_gap": str(backward - forward),
            }
            for bits, forward, backward in checks
        ],
        "elapsed_seconds": perf_counter() - start,
    }
    driver.with_name("scalar-corner-replay.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )


if __name__ == "__main__":
    main()
