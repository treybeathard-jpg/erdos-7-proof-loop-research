# Actual CRT coordinate stages

The tuple at cutoff $i$ contains the prime coordinates of the exterior period $M$ strictly below $i$. When $i$ is a prime divisor, the tuple at $i+1$ splits exactly as the earlier tuple and the current prime-power axis. When $i$ is absent, the new tuple is equivalent to the earlier one by preserving every coordinate. These maps commute with restricting a full CRT tuple. The tuple at zero has a single possible value. At $M+1$ the tuple is equivalent to the full exterior axes. [Prime step](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTStageTopology.lean:38) · [Skipped step](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTStageTopology.lean:66) · [Initial and terminal spaces](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTStageTopology.lean:79)

A kernel can therefore be composed in numerical cutoff order and applied to the exact prefix cells in the previously checked charge transport. The topology module establishes the coordinate spaces and their restriction maps. The normalized probability cascade and its schedule bounds remain separate. [CRT charge transport](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRT-history-transport-verification.md)

## Verification

From `C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system`, after preparing the predecessor modules by the commands in the CRT charge transport receipt, run `pwsh -NoProfile -File work/verify-crt-stage-topology.ps1`. The script compiles both `CRTPhysicalHistory` and `CRTStageTopology` with native Windows Lean 4.34.0 and `--trust=0`. The fresh run exited 0 and every audited conclusion printed `[propext, Classical.choice, Quot.sound]`.

| Artifact | SHA-256 |
| --- | --- |
| [CRTStageTopology.lean](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTStageTopology.lean) | `330607ea6ba8924b5561b5e9a888b4ad1c74f35bd9fb910e12db1bce6cf5bdfb` |
| [Replay script](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/verify-crt-stage-topology.ps1) | `a04f82bdc54f2afbaff553777d6c994c1fe16ab4c7ec6a3873e3bcfd8d4914fb` |
| [Native transcript](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/crt-stage-topology-lean.log) | `b4584c1ccb3ec7aa0dc981b277f0e2b586def07cbedba01ff2e96ff8134e4ec1` |
| [Finite control](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/check-crt-prefix-split.py) | `b8fe893106d0aa7a9cb08420fcb568d1d65e387e4e92e7d6c387b626dc92ff17` |
| [Finite transcript](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/crt-prefix-split-finite.log) | `5692ba8eca7e2f4f4b111c594a68ac7195e996bcfc5d28da485425b3f208eee8` |
| [Focused prior-art receipt](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/crt-prefix-split-prior-art.txt) | `dacc1510c2568f58c3187fcf8145384c55164c12a24f4ba853124c711b866b35` |

The command `C:/Users/researcher/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe -B -I -X utf8 work/check-crt-prefix-split.py` exited 0 after 43 exact stage tests. These include an empty exterior tuple, repeated skips, actual insertion, and axes of different prime-power cardinalities.

