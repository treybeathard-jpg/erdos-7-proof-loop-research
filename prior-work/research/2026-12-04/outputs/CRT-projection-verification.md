# Original covering rows and the averaged load

The native Windows Lean 4.34.0 replay accepted the CRT projection and the same-law load argument. This is private advisory evidence for the scoped sublemma. The new declarations have no independent cross-family review. The existing mixed-cofactor candidate keeps its current evidence grade.

## What Lean establishes

- The original congruence of each row is equivalent to the conjunction of its two projected congruences on a CRT lift, for arbitrary signed integer representatives and signed row residues. See [row_hits_iff](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CoverCRTProjection.lean:31).
- Starting with nonzero numerical moduli and a cover of all integers, the LCM determines the ternary height and exterior period. On every live fibre and for every exterior residue, Lean produces an original covering row with nontrivial exterior cofactor. See [lcm_cover_projection](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CoverCRTProjection.lean:118).
- Normalizing the exterior residues and forming a finite set of pairs preserves coverage. Each surviving phase has an original active row witness. See [projected_phase_cover](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CoverCRTProjection.lean:164).
- Let K be the union of retained mixed phases and D the union of discarded phases on one live fibre. Under a normalized law assigning zero weight to points in the retained pure union, the same law satisfies μ(D) − μ(D ∩ K) = 1 − μ(K). See [discarded_minus_overlap](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CoverCRTProjection.lean:210).
- On any nonempty finite collection of live fibres, the mean of μ(K) plus the mean of μ(D) is at least one. The theorem starts with actual signed integer congruences and uses one nonnegative normalized exterior law per fibre, with zero mass on retained pure phases. See [lcm_averaged_cover_load](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CoverCRTProjection.lean:274).

The previous audit started with rational load bounds as assumptions. This artifact derives the geometric coverage and the lower bound for actual same-law event charges. The arithmetic comparison for hB, the exceptional mixed charge bound hd, proof that the proposed law is normalized and supported outside retained pure phases, the cardinality estimate for the live set, and the identification of the event charges with the numerical budgets remain open in this packet. Erdős #7 remains open.

## Exact finite controls

The synthetic complete cover uses period 90 and 11 original rows. This test permits repeated moduli and an even cofactor. It is a test of the stated projection hypotheses.

| Live ternary residue | Active original rows | Distinct exterior phases | Exterior points covered before and after deduplication |
| ---: | ---: | ---: | ---: |
| 2 | 9 | 8 | 10 of 10 |
| 5 | 6 | 5 | 10 of 10 |
| 8 | 6 | 5 | 10 of 10 |

The script checks 1,980 row comparisons across the 90 CRT pairs and two lifts for each pair, one from [0, 90) and one from [−90, 0). The empty system, all-ternary cover with M = 1, height h = 0, incomplete system with one of five exterior points covered, and an inadmissible noncoprime pair all have explicit assertions. The two same-law controls have retained, discarded and overlap masses (1/36, 1, 1/36) and (0, 1, 0). Their mean uncorrected load is 73/72. The unequal first masses detect a mistaken assumption that the event unions are disjoint.

## Native replay receipts

All commands ran in `C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system`. The Lean executable reports 4.34.0 on `x86_64-w64-windows-gnu`, commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`. The read-only Mathlib manifest pins `5ed2965256430c3649e86755f9576b54eca72435`, with manifest SHA-256 `80c55ec0f31116f9173dfed1c4781be7f58f0652d6a46d390574b4239bf38e23`.

| Replay | Command | Exit code | Source SHA-256 | Output SHA-256 |
| --- | --- | ---: | --- | --- |
| [Lean source](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CoverCRTProjection.lean) | `pwsh -NoProfile -File work/verify-crt-projection.ps1` | 0 | `4732af5a156c8792ff214c9766be350e18176b41524e9696cebf28eba831dfbf` | `9e112c355015431d5bfebb85700ec6df2ed8806bbcdb6b4614ffe477927547a2` |
| [Finite Python control](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/check-crt-projection.py) | `C:/Users/researcher/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe -B -I -X utf8 work/check-crt-projection.py` | 0 | `1aaaab1b628014b8d954ec41d3c70328544d3befe8f98a98c62ee0bf68cf4f06` | `02b4ed97b632c0bdee9a3496d209fc433b6805e62ee063cd1c240416e6245340` |
| [Focused prior-art recall](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/crt-projection-prior-art.txt) | `C:/Users/researcher/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe -B -I -X utf8 C:/Users/researcher/code/ProofLoop-V3/tools/recall.py --brief --prior-art 'actual integer covering rows CRT ternary live fibre exterior projection retained discarded same law'` | 0 | `3027597d0861702cac4371028cfbc73adccdd8724fc69e4af5fb7761dfb6e2d0` | `7defbfd245159ba7baeb5acf58959c1e2281149fab2a3f13f09df862cb4acd02` |

The [Lean replay script](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/verify-crt-projection.ps1) has SHA-256 `760ddccd91191b92df82fda46488e206b99fee274f9f91d04703880763886b3c` and invokes `lean.exe --trust=0` on the source. Its [axiom transcript](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/crt-projection-lean.log) reports `[propext, Classical.choice, Quot.sound]` for the projection, subtraction and average, and `[propext]` for `Row.phase_hits_iff`. The [finite transcript](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/crt-projection-finite.log) contains the measured values above.

## Source and reservation identity

- The [December 3 bridge audit](C:/Users/researcher/Desktop/Obsidian-Vault/Foundry/Erdos7/Candidates/RES-20261203-01/bridge-audit.md) has SHA-256 `3cf97f31787f89d94a4ed4d8773cc5c2d1bd0fba10d85aa5610a79341e73be87`.
- The [frozen two-repeat note](C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/outputs/Two-repeated-mixed-cofactors.md) has SHA-256 `bbfe5d65d6387aea55cb223c792942e04bbcf98c1e184b24ec07d0e20d99bbe1`.
- Focused vault leads included the fixed mod-9 count in `ModNineFibre.lean`, the signed integer CRT conversion `OddLift.crt_spot` in `Erdos7.erdos_7.R1.H2.lean`, Schroeder's more general prime-tree `ArithmeticReduction.lean`, and Rank 9's concrete anchor-fibre weights. The implementation reuses the existing Mathlib CRT and integer cast API. The scoped claim concerns the audited mixed-cofactor application.
- The [local reservation](C:/Users/researcher/Desktop/Obsidian-Vault/Foundry/Erdos7/Candidates/RES-20261204-CRT-PROJECTION/RESERVATION.md) has SHA-256 `6b6b0c08e92296153220946ed8e23b4fe957772391cd71ada61f71a1f43c73a8`. The target directory was absent before creation and has one matching reservation afterward. The previous reservation's SHA-256 before and after was `efdcf537f72f4a3de5c4f887612ba75bd84d308b211a78bce266255fcc394909`.

