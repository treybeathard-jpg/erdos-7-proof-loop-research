# Missing exact modulus 7 — finite verification plan

Use the Proof Superpowers verify-then-formalize workflow. Status: private verification plan with an exact arithmetic control. This obligation is one component of the source-reported Claim C. Erdős #7 remains open.

## Frozen claim for a critic

Let H be normalized Haar probability on Z₇, with one depth-e cylinder of mass 7⁻ᵉ. At most one pure forbidden cylinder of each depth e ≥ 2 is present. Let U be their union. Four named mixed rows may be active in the fibre. Each active named row lies in one first digit. Let s be the number of active rows, counting rows with repeated target digits separately, so 0 ≤ s ≤ 4. Let B be the union of the other active mixed cylinders and suppose H(B) ≤ R/6 with R ≥ 0.

There is a normalized density bounded by 3/2 and vanishing on U. Enlarge the selected digits to exactly s first-digit cylinders. For the deletion consisting of this padded set together with B, the density can be chosen so that its loss on that deletion is at most max(0, R + 6s/7 − 13/7)/4. The same surviving submeasure has total mass at most S(s) = min(1, 3(7−s)/14). When using the standard nested comparison with depth-e caps (3/2)7⁻ᵉ, the positive-depth weights remain 9/7^(e+1) for e ≥ 1 and the zero weight at s=0,…,4 is respectively (11,11,11,9,6)/14.

## Prior art and dependencies

The target checks a specific modification reported in #1223413. Schroeder's Zenodo 22759614 v1.0.1 supplies the reference kernel, subprobability comparison and charged-fibre enlargement. The banked S-method-nine-prime-proof-chain describes that corresponding construction with an actual modulus-7 row. The focused recall and bank review found that source and the usual comparison barriers. This check is a scoped reconstruction of a reported calculation, with no claim of mathematical novelty.

- [Archived statement and follow-up](C:/Users/researcher/.gemini/antigravity-cli/brain/5a10e70a-38f3-40ba-9543-e9bbda67a851/scratch/erdos7_board_notes.txt), #1223413 and #1238317. The underlying full API tree has SHA-256 5531ff34d547f0e0aff83c1f1356984a98f215936fdf4e3a861c4fcde4817069.
- The UTF-8 hash of the captured note field is c5df4e511f703a03cdfe55d8f55dafca4f5d62df7aaa910f6679d1a5681e7cde for #1223413 and 8742057fbd2ef37be10391292755730311909a678a2038cfcfc578af41560384 for #1238317. The former capture ends at 4,000 characters, after the relevant claim and calculation.
- [Reference paper source](C:/Users/researcher/code/ProofLoop-V3/knowledge/results/e7_reviews_sol_astra_argon/OMEGA10_R2_SOL/nine-prime-support/paper/main.tex:355), Lemmas 3.1, 4.3 and 6.1, SHA-256 73f78621a297650176cb796f763b9279eae9533efedbbb58405efc885ef41bb9.
- [Banked proof chain](C:/Users/researcher/Desktop/Obsidian-Vault/Erdos7-Library/Statements/S-method-nine-prime-proof-chain.md).

## Proof obligations and boundary cases

- [x] Establish H(U) ≤ Σ(e≥2)7⁻ᵉ = 1/42, even if the pure cylinders overlap. In the finite model with depth bound 0 or 1 the sum is empty. Check the geometric identity for depth N ≥ 2 before taking its limit.
- [x] Pad the selected target set deterministically to s distinct digits of the full seven-digit alphabet. An empty selection uses no padding. Coincident target rows still use at most s digits, and s ≤ 4 leaves at least three digits outside. No digit is reserved for a bare-7 class.
- [x] Write G for the complement of U, the padded cylinders and B. If H(G) ≥ 2/3, put all new mass on G. Otherwise use density 3/2 on G and fill the remaining mass uniformly on Uᶜ ∖ G. The cap holds since (3/2)H(Uᶜ) ≥ 1. The loss is max(0,1−(3/2)H(G)), with the exact cutoff included. Use H(G) ≥ 1−1/42−s/7−R/6 to get the displayed majorant. This algebra does not require the union bound's lower bound on H(G) to be positive.
- [x] The same surviving submeasure is supported outside the s padded digits, giving S(s) without any extra charge. It retains the individual cylinder caps (3/2)7⁻ᵉ. For s ≤ 4, S(s) ≥ 3/14. Therefore all positive-depth nested tails use their full cap, and the geometric atom splitting gives the table. At s=2 the mass bound is still 1, while it drops to 6/7 at s=3 and 9/14 at s=4.
- [x] Run the rational finite control for depth bounds 0–8, all s and all possible union cardinalities in the depth-2 model consistent with the three upper capacities. Check both sides of each ideal loss cutoff and the exact equality cases.
- [ ] Give a clean-context critic the first two assumption paragraphs with the numerical conclusions withheld. Ask for the best bound obtained from the union and density caps, verify the same-process requirement, and ask for the needed proof obligations identifying actual rows with this abstraction. Seal the critic's reconstruction before comparison. A same-provider critic is an adversarial review. Cross-family blind comparison requires a separate family and an evidence log.
- [ ] If this target is selected for formalization, start with a finite probability space and rational budgets. Prove the two branches of the normalized-density construction, the padding cardinalities and the 5-entry table in Lean. Use exact numerics, immutable challenge text and a match to the existing nested comparison. Record source, command, exit, SHA-256 and kernel axiom audit. The analytic reduction to all covering systems, exact author phase tables and a separate verified cascade are later obligations.

## Sequencing

This calculation does not establish Claim C and should travel with its CLAIMED source label. It touches no locked theorem statement. It gives a small exact check the critic can run without the 6,120-row cascade or the rank-17 Claim B comparison.

## Native verification after the reboot

A clean Codex critic received only the assumptions and independently recovered the loss bound, surviving mass bound and all five zero-depth weights. The critic identified the order of choices as essential. The density may use the actual current bad set. Choosing it before learning that set leads to a different bound. The reference paper explicitly permits the full fixed family and the earlier actual coordinates as information for the kernel. Its auxiliary comparison variables are outside that information set. This was an independent reconstruction within one model family. A separate Agy reconstruction was requested.

[MissingSevenMass.lean](MissingSevenMass.lean) constructs a normalized density on finite atoms with arbitrary nonnegative rational weights summing to one. The same density gives the deletion bound and surviving-mass bound. The proof derives the finite geometric tail from depth two, bounds the union even when cylinders overlap, and uses the actual union of the padded and remaining bad events. The inputs still include the Haar size bounds for the actual deeper rows, the exact mass of the padded first digits, and the bound on the remaining bad items. Those inputs and the rest of the prime cascade must be established for the covering application. The zero-depth table describes an upper comparison measure.

Windows Lean 4.34.0 with `--trust=0` exited 0 for all four printed theorems with only `propext`, `Classical.choice` and `Quot.sound`. The separate arithmetic control exited 0 for 4,594 finite cardinality cases. The native receipt records the exact commands, paths and SHA-256 values. This receipt belongs to the finite-fibre calculation. [Native receipt](MissingSevenMass-native-receipt.json)

The source's threshold 20/7 applies to its baseline convention 1+R+6s/7. The equivalent cutoff in the expression R+6s/7 is 13/7. The choice of convention must be fixed before comparing row files.

## Exact control receipt

- Path: C:\Users\researcher\Documents\Codex\2026-12-04\decide-the-best-host-operating-system\work\check-missing-seven-stage.py
- Command from the session workspace: python -B -I -X utf8 work/check-missing-seven-stage.py
- Exit code: 0
- SHA-256: 8c9e47fb042f9051d931005770b6f390d1adc9a67f4a88d2bf0540eda4238b15
- Result: 4,594 depth-2 cardinality cases. Zero weights 11/14, 11/14, 11/14, 9/14, 3/7.
