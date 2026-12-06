# Scheduled adaptive law and the original-row covering load

At each actual exterior prime, the scheduled construction uses one selected `PhysicalDistortion.stage` kernel for each earlier history. The adaptive law preserves that kernel's exact stage rectangle and pure avoidance all the way to the full CRT period. Uniform reference weights have exactly $1/p^e$ mass on each signed depth-$e$ cylinder, including depth zero. The scheduled cap uses only positive depths. The constructor `ScheduledStageData.ofUniform` derives the reference condition from this exact count. [Original-row exceptional charge](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTScheduledLaw.lean:142) · [Uniform reference cylinder](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTUniformHaar.lean:56)

The selected laws yield the original-row inequality
$$
1\le \mathbf{E}_T\,\mu_t(\text{retained mixed union})
 + \mathbf{E}_T\,\mu_t(\text{discarded pure union})
 + 2/35.
$$
Here the covering event, pure avoidance, retained union, and exceptional discarded union all use the same adaptive exterior laws. Pure phase hits must be identified with the chosen forbidden events on the actual axes. [Same-law covering load](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTScheduledSameLawLoad.lean:147)

A stronger kernel bundle now invokes the stage constructor at its actual reference survival $s$ and exposes the bound $H(B)/[s(1-δ)]$ for every coordinate event $B$. Any positive fibre-specific lower bound on $s$ therefore sharpens the retained-stage bound on those very kernels, while the saturated lower bound still gives the exceptional-cylinder cap. The corresponding same-law covering theorem takes this same kernel bundle as input. Its explicit least-prime premise is the routine positive odd exterior-period consequence already used in the scheduled-law proof. [Actual-survival selection and domination](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTActualSurvival.lean:29) · [Covering load for those kernels](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTActualSurvival.lean:96)

## What still connects this to the frozen result

- Select the actual retained pure phase sets at the scheduled counts, prove their positive survival and the correspondence between phase hits and forbidden events on their actual prime-power axes.
- Identify the supplied `bad` event on each prefix with the actual union of retained mixed rows whose greatest exterior prime is the current coordinate.
- Apply the reverse comparison to the exact stage charges on this law, bound pure overflow by the saturated allowance, and verify the resulting occupancy upper bound against the frozen numerical budget.

The separate clean-context source review found no prefix boundary or law mismatch in the conditional construction. It prompted the actual-survival refinement above. The running evidence remains private and scoped. The December 3 mixed-cofactor result and Erdős #7 remain open.

## Native replay receipts

Run from `C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system` after the [adaptive law replay](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRT-adaptive-law-verification.md). Both commands use native Windows Lean 4.34.0 with `--trust=0`, exited 0, and printed only `[propext, Classical.choice, Quot.sound]` for the audited results.

| Replay | Script SHA-256 | Transcript SHA-256 |
| --- | --- | --- |
| `pwsh -NoProfile -File work/verify-crt-scheduled-law.ps1` | `9f656407b71337d9b8cce8a1dfbe66ce485db36bc037f60cac023835e094b8b3` | `91dcc3d7a75da4895055c787de9f918c735d68500d4b497b053040d8c681c9ff` |
| `pwsh -NoProfile -File work/verify-crt-actual-survival.ps1` | `47c37ae9cd0ecdf573cb4c16058fad3cbd03585761f790a19e46efcb2cd008e5` | `f1846eda8f3ecf8dcd8079421793c260cc5a5d1d2cfdc1c685980c774dfc3e71` |

| Source | SHA-256 |
| --- | --- |
| [CRTScheduledLaw.lean](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTScheduledLaw.lean) | `3c62b078bce4d96893012ecdca27e790a5df9273412962f1b7416093db83ccb6` |
| [CRTUniformHaar.lean](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTUniformHaar.lean) | `c90f8f28ee1bbad7bf40dc2113cf2004e88fa68823921084a9134c2b0698683e` |
| [CRTScheduledSameLawLoad.lean](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTScheduledSameLawLoad.lean) | `b4acec9003c86d7b5e3dd8ece732a2eeba16df6620b9ae84e3b198a72e596c47` |
| [CRTActualSurvival.lean](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRTActualSurvival.lean) | `4a38f5afd7a87fa27248fe74f27bf4e75a5bf54ad41d2939921325954c17346c` |

The second replay checks the final same-law source after extracting its generic covering adapter. The earlier source reviewed by the clean critic has SHA-256 `8674e7de1f73a3158cb5f5ae97d8f1681e54c44e1f873f991289c02ca482deef`. That refactor preserves the statement of `lcm_scheduled_same_law_load`.

The command `C:/Users/researcher/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe -B -I -X utf8 work/check-crt-actual-survival.py` exited 0 after 1,152 exact actual-survival and saturated-cap comparisons on the same selected kernel. [Control source](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/check-crt-actual-survival.py), SHA-256 `1d97170719f51026f88e730a5af014d709ac46cb3f74fadc7e92a46c20dea3c7`. [Finite transcript](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/crt-actual-survival-finite.log), SHA-256 `0b08a44108b2c70c53e2a88bb3018d058511b691b9890bf9fef5c46447a307ce`.

