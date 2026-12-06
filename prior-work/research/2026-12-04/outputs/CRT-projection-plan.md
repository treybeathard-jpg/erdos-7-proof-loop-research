# CRT projection and same-law averaging for the mixed-cofactor bridge

Status: private proof plan for a scoped arithmetic and coverage lemma.

## Frozen statement

Let h and M be natural numbers, with M positive and coprime to 3^h. Let original row j have integer residue a_j and modulus 3^(i_j) d_j, where i_j ≤ h and d_j divides M. A fibre t : Fin (3^h) is live when every original row with d_j = 1 fails the congruence t ≡ a_j modulo 3^(i_j). Then for every x : Fin M there is an original j with d_j ≠ 1 such that t ≡ a_j modulo 3^(i_j) and x ≡ a_j modulo d_j, provided the original rows cover ℤ. For any integer z mapping to t and x, these two projected conditions are equivalent to z ≡ a_j modulo the original modulus. Oddness and distinctness are immaterial to this step.

The application uses the same nonnegative rational law on the exterior on each live fibre. Merge rows with identical pairs (d_j, a_j mod d_j), retaining a witness from the original rows. Partition phases into retained pure, retained mixed and discarded. On the support avoiding retained pure phases, the pointwise indicator of the retained mixed and discarded unions sums to at least one. Sum against the same law and average over any nonempty finite set of live fibres. The resulting lower bound concerns actual event charges. Numerical upper bounds hB and hd and construction of the paper's conditioned/distorted law are separate.

## Dependencies and edge conditions

- Coprime CRT on the ambient pair gives an integer lift for every coordinate pair. Restrict both congruences using i_j ≤ h and d_j ∣ M.
- Integer CRT gives the reverse direction for the original row. In particular the two congruences identify the same original row, including for negative residues.
- Live rejects d_j = 1, while i_j = 0 places no restriction on t. With h = 0 there is one fibre. With M = 1 every valid cofactor equals 1, so there can be no live fibre in a covering system. The empty cover fails even at z = 0.
- Distinct original levels can share the exact same exterior phase. Merging preserves the cylinder when the exterior cofactor and residue modulo it agree. A partition removes a retained-pure phase from the load only through its zero contribution under the same law.
- Test a complete cover with pure ternary rows and duplicate exterior phases, all live coordinates, negative representatives, at least one proper projection of each ambient modulus, and an exterior modulus not coprime to 3 rejected as an inadmissible ambient input.
- Final gates are exact source/command/exit/SHA-256, native Windows Lean 4.34.0, and explicit allowed axiom lists. The existing blinded review is a separate assignment.

