# Finite adaptive exterior law

The Lean construction starts from weight one on the empty prefix. It copies weights across absent indices and multiplies by the chosen current-axis kernel at each actual prime. It then identifies the terminal prefix with the full exterior CRT tuple. This constructs a single adaptive finite law, with no independence assumption. [Construction](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTAdaptiveLaw.lean)

Every normalized kernel preserves the earlier marginal. The final joint mass of an earlier prefix cell and a current-axis event equals the earlier weight times the selected kernel's mass. The local cap is therefore valid under the final law even for a zero-mass earlier history. If the kernel gives a pure-forbidden coordinate zero weight, the final law gives every tuple containing it zero weight. [Normalization](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTAdaptiveLaw.lean:87) · [Exact stage rectangle](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTAdaptiveLaw.lean:97) · [History cell cap](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTAdaptiveLaw.lean:118) · [Pure avoidance](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTAdaptiveLaw.lean:148)

## Native replay

From the session workspace `C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system`, prepare the modules using the [CRT topology receipt](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRT-stage-topology-verification.md). Then run `pwsh -NoProfile -File work/verify-crt-adaptive-law.ps1`. The fresh native Windows Lean 4.34.0 replay uses `--trust=0`, exits 0, and reports exactly `[propext, Classical.choice, Quot.sound]` for every audited conclusion.

| Artifact | SHA-256 |
| --- | --- |
| [Adaptive law](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTAdaptiveLaw.lean) | `9d35df4a8ad3e4729cdf1e1c110292889018ddfb00c854207eda0b711d11cacb` |
| [PhysicalDistortion dependency](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/PhysicalDistortion.lean) | `2b0d0776926ce655ac836b028da26218b57c7234fb9ea592fcac5de5d810ebdb` |
| [Replay script](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/verify-crt-adaptive-law.ps1) | `14c1ba9f4ea3fddbece03ea0d607b52905e73400ee00e1fb106376a6deec9e42` |
| [Axiom transcript](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/crt-adaptive-law-lean.log) | `72692902ad5741cc8143fad9bd90e7dfd8682c3818c72c478b77102ee2d87a7c` |
| [Finite control source](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/check-crt-adaptive-law.py) | `639bab71814e89665384284400234ce8394b2133d245d1acb64e337b93b573f3` |
| [Finite transcript](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/crt-adaptive-law-finite.log) | `b535ea9d7dcf39630628f11e40e634cd6f2360d7ab28758699de2be459edb045` |
| [Focused prior art](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/crt-adaptive-law-prior-art.txt) | `df5ed2f9f75ff8c99e0ad43e33a17c41d961f3cf23f280978ba0d38d83da69b5` |

The finite command `C:/Users/researcher/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe -B -I -X utf8 work/check-crt-adaptive-law.py` exited 0. It checks a correlated finite cascade, 12 exact joint masses, skipped stages, zero-weight history cells, a failed-normalization control, and 150 reference-cylinder counts. The adjacent Schroeder finite-law proof already treats a one-step conditional cap. This module iterates the supplied local normalization and exact rectangle through the actual prime-indexed CRT spaces.

