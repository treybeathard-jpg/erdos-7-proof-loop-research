# Squarefree tau-three backend for R3.H1

`Flights.FD121T3.Solution` supplies the existing theorem
`SchroederCovering.tau3_holds : SchroederCovering.tau3Statement`.
The theorem excludes finite covers by odd squarefree moduli greater than one
when modulus 3 occurs at most twice and every other modulus appears at most once.
The separate R3.H1 front end uses this theorem to rule out the corresponding
one-repeated-prime witness for all odd primes. Neither result resolves Erdős #7 itself.

The 58-module source closure comes from the `lean/tau3` part of
`treybeathard-jpg/erdos7-odd-coverings` at
`0e7f2f1b05a3299bfb0ae3f41a1e5dedb4146dfb`.
`source-manifest.json` records each Git object and SHA-256.
The backend imports the proven solution rather than the provisional
`Tau3Challenge.lean` declaration. The generated audit imports the solution and
prints the theorem signature and transitive axioms.

## Replay

Use Lean 4.33.1 and the prebuilt Mathlib checkout at commit
`0df444a360eaa60ab8c11dca51a86af692955474`. For example, use the pinned
FormalConjectures project at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
with its Lake dependency build available. From the extracted folder, set
`TAU_PINNED_PROJECT` to that checkout's absolute path and `TAU_LEAN` to the
absolute path of the pinned `lean` executable, then run `python -B -I build.py`.
No original checkout files are edited. This builds only the local package and
puts its modules under `lib`. Import these with that folder first in
`LEAN_PATH`, followed by the pinned project's own library directories as
printed by the script.

The historical sources emit a few linter and deprecation warnings under
4.33.1. The replay judges successful elaboration and the actual theorem's
transitive axiom list rather than treating those notices as failures.

`compatibility.diff` records the proof-script changes against upstream.
The derivative and real-cast proofs discharge extra reflexive equalities from
`convert` under the pinned version. The product bounds use the pinned name
`Finset.prod_le_prod` for the same lemma. No theorem statement or numerical
input changed.
