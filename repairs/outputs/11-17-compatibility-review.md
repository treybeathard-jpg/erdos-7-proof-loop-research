# Erdős #7 · Private fixed-schedule review of the {11,17} case

## What crossed one

All three runs use the 3,240 archived exterior parameters for `V4_LB_35_11_17`, including `gamma_7=2`, with head cutoff 30,000, terminal cutoff 2²⁴ and outward integer rounding at scale 10³⁰.

| Model | Largest integer divided by 10³⁰ | Maximizer |
| --- | --- | --- |
| Archived V4 | 1.003198493001162464653446821147 | Case 2, v_B, (0,1,1) |
| Distinguish modulus 45 in the head, leave its cell in the surviving region | 1.003198493001162464653446821147 | R, w=4/15, v_B, (0,1,1) |
| Distinguish modulus 45 and remove the newly covered part of its cell | 0.998910679289883433378110187980 | B, v_B, (0,0,0) |

The last row clears one by 0.001089320710116566621889812020. In plain language, if the class modulo 45 covers part of a cell early, the later calculation must use the smaller surviving region in that same cell. Recording where 45 goes, by itself, leaves the old worst value intact. The exact third row takes the maximum over 297 Case-2 endpoints and carries through both original Case-1 and Case-0 checks.

The round-7 BBMST pair filter was tested separately on 23 distinct odd moduli. When all earlier residues align, enabling the filter preserves the entire pair bound, 26239/412335. Changing one earlier residue drops it to 3427/58905. The lemma bounds a second moment on a distorted prefix measure. The V4 calculation bounds an expected positive excess on a conditioned survivor set. A pair saving on a chosen placement does not supply a uniform deduction from V4. [BBMST declaration](https://github.com/google-deepmind/formal-papers-2022/blob/b568db3c84484513545a24677028973429702e8f/arxiv/2211.01417/Papers/arxiv_2211_01417/Moments.lean#L604-L614)

## Independent checks and remaining proof obligation

The exact computation uses a uniform upper bound on the mass of a live cell. On the strip newly removed from the red branch, the coordinate-5 multiplier is one. Removing that strip subtracts its former twofold contribution, with a correction where the blue branch survives and has larger remaining mass. Each integer hinge uses the full first moment and exact point masses below its threshold. The coefficient controlling substitution of the head loss is positive, since the independently recorded upper bound on J_base is 0.040751094883335703958430566757.

A second implementation enumerated the coordinate partitions for hinges 0 through 7 at every Case-2 endpoint. It matched 2,376 exact values and used Agy's five-zone closed form for the infinite first moment. An independent reviewer checked the full list of 299 labels, maxima, and signs. The preliminary floating run returned 0.999181 on the same schedule. Its earlier cutoff on exterior prime-power exponents explains most of the difference, with a smaller offset from the high-hinge cutoff.

The exact result applies to the finite endpoint model. A proof for every legal odd covering still depends on the geometric domination and the reduction to these endpoints. The model has a convex kink in the amount removed by 45. A proof using affinity there needs correction. The uniform-cell-cap version admits a convexity argument. A pinned guest Lean receipt for the full implication remains outstanding.

## Local replay

From the session workspace run native `python -B -I -X utf8` followed by the script named below. All five processes exited 0. For the archived V4 row, the wrapper specifically requires the original verifier to reject the candidate at its final threshold assertion. The JSON receipts record the checker, schedule, and input hashes.

| Script | Output | SHA-256 of output |
| --- | --- | --- |
| [Archived V4](../work/replay_11_17_compatibility.py) | [83 integer values](11-17-v4-integer-replay.json) | `0a623579541eea2fe7b472755bdbdb58d21462975863722772cd4dc80c7ef94a` |
| [Head split alone](../work/ablate_45_cell_removal.py) | [299 integer values](11-17-split-only-exact.json) | `aa18fa9c063e71758d5211e3c06188ec76c6ec7357eedda1690b85a5d515c2d7` |
| [Head split and cell removal](../work/check_single_cell_endpoints.py) | [299 integer values](11-17-uniform-exact-endpoints.json) | `e0a854af74825a419e4a6998f67c657d68ae9bfbe65813635b77308257da6a1e` |
| [Low-hinge cross-check](../work/check_single_cell_controls.py) | [2,376 checks](11-17-single-cell-exact-controls.json) | `dad40c2905c9ff1cfa5bff92839f65c70cca9ad4c15adf12dde1410f5b5e1efc` |
| [BBMST prefix controls](../work/prefix_pair_controls.py) | [Exact pair comparisons](11-17-pair-controls.json) | `6ce3c66ed74817a9b99e9168824b2cf65243d1e4225fbd20c2c513c194b33f80` |
