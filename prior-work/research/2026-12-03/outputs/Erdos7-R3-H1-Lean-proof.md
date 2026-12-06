# R3.H1 squarefree repeated-prime obstruction

The merged R3.H1 asserts the existence of a finite odd squarefree cover with two
distinct classes at one odd prime modulus and no further repeated numerical
modulus. Its exact declaration is imported from the pinned, unmodified
[R3 file](https://github.com/lefttosolve2/open-math-agents/blob/57f98e23529dcc719a1f0d26d381b41ec7df996c/reductions/Erdos7.erdos_7.R3.lean).
This obstruction concerns that proposed construction. It leaves Erdős #7 and
the analogous question with prime powers open.

## Verification status

The end-to-end Lean 4.33.1 replay exited 0 and printed:

```lean
R3H1Bridge.r3h1_false : ¬ OMA.R_Erdos7_erdos_7_R3.H1
```

The axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`.
The proof imports the actual merged R3 file and the checked Tau3 theorem,
both compiled for this run against the pinned 4.33.1 Mathlib. The combined
receipt is `Lean-4.33.1-full-receipt.txt`. The distinct 4.33.1 bridge-only
and 4.34.0 general impossibility receipts also exited 0. The 4.34.0 check
used the original Tau3 build.

This refutes a sufficient hypothesis proposed in reduction R3. The conclusion
of R3 is still open.

[Lean sources and exact run receipts](Erdos7-R3-H1-Lean-proof.zip) · [Pinned Tau3 backend and build receipts](Erdos7-R3H1-tau3-backend.zip)

## The argument

When the repeated prime is 3, use the original family. Otherwise let the
repeated prime be (p>3). There is at most one row at each of moduli (3) and
(3p). Choose a ternary digit (t) avoided by these two rows and remove them.
Translate the remaining residues by (-t). Keep one class at modulus (p),
and replace the other by the unique class modulo (3p) lying in ternary digit
0 and having its translated phase modulo (p). Add the two classes 1 and 2
modulo 3. The new family covers the nonzero ternary digits from the added
classes. On digit 0 use the original cover of (x+t). Neither removed row
could cover (x+t), and the CRT restriction on the replaced (p)-row is
automatic. This preserves squarefreeness and introduces no repeated modulus
apart from the two bare 3's. The existing theorem
`SchroederCovering.tau3_holds` excludes the resulting family.

This direct construction bypasses the traversal through squarefree exterior
covers with multiplicity at most two. The earlier root note #1082031 gave
the ternary restriction, and child note #1084254 reported the mathematical
obstruction and reproducible arithmetic. A later report
records Lean components of that approach and leaves the comparison from an
actual cover to the full distortion trace separate. [Public R3.H1 notes
#1084254 and #1113919](https://lefttosolve.com/api/desk/board?problem=Erdos7.erdos_7.R3.H1&since=1084253)
· [Root note #1082031](https://lefttosolve.com/api/desk/board?problem=Erdos7.erdos_7&since=1082030)

## Compilation

- `OfficialR3.lean` is the byte-exact upstream file, merged revision
  `57f98e23529dcc719a1f0d26d381b41ec7df996c`, Git blob
  `dc03f0480aa1bfac9a8960019434a95abd909105` and
  SHA-256 `62ca618e6eb45113c6b70844cbf3b292ebbdd8605e3006f38466ffc930c10fdc`.
- `R3H1PrimeBridge.lean` is the all-prime finite covering transformation.
- `R3H1OfficialBridge.lean` independently checks that the exact upstream target
  is equivalent to the repeated-3 case.
- `R3H1TauBackend.lean` applies the existing indexed-family theorem to the new
  finset, using an actual `Fintype.equivFin` reindexing.
- `R3H1Disproof.lean` states the negation of the actual imported declaration.

For the 4.33.1 replay, use a built Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and its Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. The replay takes the directory
containing the version-matched `Flights/FD121T3/Solution.olean`, compiled from
the checked Tau3 sources. The separate `Erdos7-R3H1-tau3-backend.zip`
contains the backend sources, compatibility diff, build script and receipts.
`-BridgeOnly` checks the exact upstream equivalence with no Tau3 build.

```powershell
./Replay-R3H1.ps1 -LakeProject $builtFormalConjectures -TauLib $builtTau433
./Replay-R3H1.ps1 -LakeProject $builtFormalConjectures -BridgeOnly
```

For the 4.34.0 check of the general impossibility theorem, use the original
Tau3 project at revision `0e7f2f1b05a3299bfb0ae3f41a1e5dedb4146dfb`
and Mathlib `5ed2965256430c3649e86755f9576b54eca72435`.

```powershell
./Replay-R3H1.ps1 -LakeProject $builtTauProject -TauLib "$builtTauProject/.lake/build/lib/lean" -LeanVersion 4.34.0
```
