# Counting live ternary fibres

The target uses the existing `Row.ofCongruence` and `Live` on each residue in `Fin (3^h)`, with `h = v₃(lcm m)`. For a finite family of pairwise distinct numerical moduli above one and arbitrary signed residues, prove `(3^h + 1) / 2 ≤ live.card` in natural numbers. In particular the live finset is nonempty. Reuse this finset as the averaging domain for the existing load theorem, keeping the law hypotheses.

1. Normalize each signed row residue modulo its positive ternary power. Use Mathlib's `Nat.count_modEq_card` and `Fin.map_valEmbedding_univ` to count the original congruence class exactly as `3^(h-i)` when `i ≤ h`.
2. Restrict to pure ternary rows. A row of depth zero and cofactor one would have modulus one. Equal depths on this restricted set imply equal numerical moduli and thus equal indices.
3. The nonlive finset is the union of the pure ternary classes. Move the upper sum through the injective depth map `j ↦ h-i_j` into `range h`. Prove twice this geometric sum plus one equals `3^h` by induction.
4. Take the complement and derive the lower count and nonemptiness. Verify base cases and signed residue checks before Lean. Preserve the earlier Lean source and receipts by building a new follow-up module.

