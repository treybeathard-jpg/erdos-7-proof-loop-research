---
type: statement
id: "S-theorem-tau3-equals-3"
label: LEAN
generated: erdos7-statements
---


# tau_3 = 3 (Lean): no covering of Z by odd square-free moduli > 1 using 3 at most twice and every other modulus once; three classes mod 3 cover.

**Statement.** No finite covering of Z by residue classes has odd square-free moduli > 1 with the modulus 3 used at most twice and every other modulus at most once. Three classes mod 3 cover Z, so tau_3 = 3 (S-definition-tau-p-t-p). Lean: SchroederCovering.tau3_holds : tau3Statement (hypotheses ModuliGtOne, OddModuli, SquarefreeModuli, DistinctExceptThree, AtMostTwoThrees; conclusion not Covers); the upper bound and tau3Statement iff IsLeast tau3Values 3 are proved in the challenge file.

**Scope.** Square-free (H_3) form only: not a Lean statement about S1 coverings with squares, and it does not decide Erdos 7. The proof is self-contained: criterion v2 was its route, not a premise. Novelty rests on non-exhaustive searches; Harrington 2015 was not read.

**Label.** LEAN.

**See also.** [[Erdos7-Library/Statements/S-definition-tau-p-t-p]] [[Erdos7-Library/Statements/S-definition-odd-distinct-covering]]

**Implies.** [[Erdos7-Library/Statements/S-theorem-s1-iff-h3]]

**Rules out.** [[Erdos7-Library/Statements/detail/S-theorem-tau3-equals-3-detail#Rules out|3 exclusions]].

**Do not redo.** [[Erdos7-Library/Statements/detail/S-theorem-tau3-equals-3-detail#Do not redo|Do not redo details]].

**Open edge.** Whether Harrington 2015 already poses or answers the square-free question at p = 3; a Lean proof of tau_p >= 3 for p >= 5 (currently CHECKED only).

**Conflicts.** [[Erdos7-Library/Statements/detail/S-theorem-tau3-equals-3-detail#Conflicts|Conflicts details]].

**Sources.** [[Erdos7-Library/Statements/detail/S-theorem-tau3-equals-3-detail#Sources|9 citations]]; 2 record rows.

[[Erdos7-Library/Statements/detail/S-theorem-tau3-equals-3-detail|Detail]].
