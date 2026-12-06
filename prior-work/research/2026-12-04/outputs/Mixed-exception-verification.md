# Physical exceptional mixed charge

Lean recovers two original active rows at different ternary depths from two distinct projected phases of a fixed exterior cofactor. The recovered rows have genuinely different signed residues modulo the cofactor. Choosing one phase from each nonempty mixed cofactor leaves discarded mixed phases only at a repeating cofactor. With at most one repeating mixed cofactor, the mean discarded mixed count is at most one. [Original repeat predicate](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/MixedException.lean:24) · [One retained phase](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/MixedException.lean:103) · [Discarded count](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/MixedException.lean:167)

The mixed discard set is the actual mixed part of the complement of the retained phases, even after arbitrary pure retention. If an exterior law has nonnegative weights and every actual discarded mixed phase has same-law cylinder mass at most (c), their union has mean mass at most (c) over the canonical live set. Choosing (c=2/35) requires a proof of the uniform cylinder cap for the paper's actual distorted law. [Physical discard identity](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/MixedException.lean:205) · [Original-modulus charge theorem](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/MixedException.lean:294)

## Verification

Commands ran in `C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system`. The chained Lean check uses native Windows Lean 4.34.0 with `--trust=0`, and the relevant declarations report only `[propext, Classical.choice, Quot.sound]`.

| Operation | Command | Exit | Source SHA-256 | Output SHA-256 |
| --- | --- | ---: | --- | --- |
| [Lean check](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/MixedException.lean) | `pwsh -NoProfile -File work/verify-mixed-exception.ps1` | 0 | `286707049a3ffc5090f556eb9c9a76c86751600ff9afc94997b4eb666c8fc52a` | `b7d7ab7041d3eb75d7376c0688b5403828b918dd64833018806deba8cf14d42c` |
| [Finite controls](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/check-mixed-exception.py) | `C:/Users/researcher/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe -B -I -X utf8 work/check-mixed-exception.py` | 0 | `d4211956c78761d2efb2fb7cabd1804c76b08a3112045e9008765952bf0b0307` | `ea8040ee8b26026b24c5fa84ff6792e2c9cf77db8b888d7572bb4e4ecb3b02e8` |

The verifier script SHA-256 is `d729b12f4696cee730473c3dd581666a9ac9ab1ef56833d4b90337f700fd151b`. The finite controls distinguish identical phases, zero repeats, a single repeat with mean discarded count (2/3) and Haar charge (2/105), and a two-repeat case that violates the singleton-exception hypothesis. Focused prior-art recall exited 0 and is preserved at [mixed-exception-prior-art.txt](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/mixed-exception-prior-art.txt), SHA-256 `1ab12a47b9eba0c8456d3a3f9c9564bf58608b77c3bc2ddb24dcdcdd75b19283`. The separate earlier TowerObstruction work uses one exact projected residue per cofactor conditionally. The present scoped module connects the mixed-exception count to averaged union charge.

Cross-family review of these new declarations is pending. The old candidate and conjecture keep their evidence grades.

