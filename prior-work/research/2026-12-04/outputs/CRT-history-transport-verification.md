# Transporting earlier CRT histories to the exterior law

The native proof identifies two histories of exterior residues exactly when their CRT tuples agree on all prime coordinates strictly below the current prime. Every unused integer index has exponent zero and contributes a constant, and the equality includes exterior period one. An actual coordinate component matches the corresponding signed congruence at the cofactor's prime-power depth. [History equality](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTPhysicalHistory.lean:19) · [Signed coordinate component](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTPhysicalHistory.lean:47)

Each realized encoded history cell is the pullback of an actual CRT coordinate-prefix cell. Their intersections with a fixed cylinder component have equal weighted masses under the same transported law. Unreachable encoded histories have zero mass on both sides. Consequently the source's $2/35$ exceptional average on original odd rows follows from the local cap on each CRT prefix cell, measured under the same normalized law. [Cell-cap transport](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTPhysicalHistory.lean:70) · [Original-row application](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTPhysicalHistory.lean:105)

The remaining law obligation is to supply the joint/earlier-cell inequalities for the particular scheduled distorted law on `PhysicalCRT.Axes M`. Those bounds must use the true retained pure sets and the final law that enters the covering inequality. The arithmetic schedule, finite disintegration, signed CRT identification and averaged exceptional counting already connect that local input to the numerical exceptional charge.

## Verification

Run in `C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system`. The predecessor command `pwsh -NoProfile -File work/verify-physical-history-caps.ps1` rebuilds the common dependencies. Then `pwsh -NoProfile -File work/verify-crt-history-transport.ps1` rebuilds `PhysicalCRT` and `PhysicalHistoryCaps` and checks the new module. Both commands exited 0 under native Windows Lean 4.34.0 with `--trust=0`. All four new declarations print exactly `[propext, Classical.choice, Quot.sound]`. [Predecessor receipt](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/Physical-history-caps-verification.md)

| Artifact | SHA-256 |
| --- | --- |
| [CRTPhysicalHistory.lean](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTPhysicalHistory.lean) | `f7e7403132591a66bd5aea95377542276eea763d2594618ec509e3312f93eeaa` |
| [PhysicalCRT.lean](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/PhysicalCRT.lean) | `18b77d6737a29b78c8905b81fc388b8bcd6241dde5f8de237e285b42014142d9` |
| [Replay script](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/verify-crt-history-transport.ps1) | `6618b223f304a14c4fb9971211cc4df67bc123622373ceaaef6dc1c828858ec4` |
| [Axiom transcript](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/crt-history-transport-lean.log) | `6f27107d6e5cd0ab09ddc9c5f962eb84e6c37db1a4fa3d21456d72d853ec70e1` |
| [Finite controls](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/check-crt-history-transport.py) | `ff629ae021d1ee2fc43335bda8bce6f078f10ba695776866822e641ed14c62ef` |
| [Finite transcript](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/crt-history-transport-finite.log) | `57815af82f1fc9936eaed8f63ecf1bfe8a81b0e1eb0bd452ab1e2d289931ed1a` |
| [Prior-art receipt](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/physical-history-crt-prior-art.txt) | `6b2241e6665f646cc8c8d9c9191e37660a98c0108ad30809b234a569561df43a` |

The command `C:/Users/researcher/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe -B -I -X utf8 work/check-crt-history-transport.py` exited 0. It checked 10,752 exact residue/history restrictions across six periods, including period one and zero cut, plus 350 weighted signed component/history equalities and an unreachable history. The focused prior-art command used the same Python with `-B -I -X utf8 C:/Users/researcher/code/ProofLoop-V3/tools/recall.py --brief --prior-art 'CRT coordinate tuple prime prefix history equality transport finite pushforward pullback covering events'`, exit 0.

