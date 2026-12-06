# A kernel-checked conditional reduction for Erdős problem 7

An odd cap-four donor with period coprime to 210 would give a positive answer to Erdős problem 7. Lean checks this implication against the exact upstream proposition. The sole hypothesis is that such a donor exists. Finding one or ruling out this donor family remains open in this packet.

The donor is a finite cover of the integers by at most four residue classes at each nontrivial divisor of its period. The Lean declaration uses four residue functions and pads palettes with repeated residues. It chooses all three auxiliary terminal moduli internally. With $B=210M$ for donor period $M$, they are $B+1$, $B(B+1)+1$, and $B(B+1)(B(B+1)+1)+1$. These are odd, greater than one, pairwise coprime, and coprime to $B$. AGY's lift only requires these properties, so the three numbers need no primality proof.

AGY's original lift builds a list of pairs consisting of a distinct positive odd modulus greater than one and its residue. The adapter indexes this list by its finite positions and turns each modulus into the principal ideal it generates in $\mathbb Z$. Mutual divisibility of positive generators yields injectivity of the ideal assignment. The conclusion is `type_of% Erdos7.erdos_7`, taken directly from the imported upstream declaration. The proof uses its type and does not invoke the conjectured theorem as a proof.

[AGY's unchanged lift source](S4ToErdos7Lift.lean) · [Lean adapter and conditional theorem](S4ToFormalErdos7.lean) · [Pinned upstream statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/7.lean)

## Kernel replay

The check used Lean `v4.33.1`, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and its manifest's Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that checkout, build the upstream statement and compile both proof files. This PowerShell example expects `$packet` to be the absolute path to a directory containing the two Lean files.

The existing Codex replay used the checkout `C:/Users/researcher/Documents/Codex/2026-11-29/read-https-lefttosolve-com-join-txt/work/fc`, where `.lake/build/lib/lean/FormalConjectures/ErdosProblems/7.olean` has SHA-256 `3c04042879d78eb15f4a1b080999d2d8336cf029938af21e0ee7c9d3e90adfd2`, and its cached lift is `C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_coordination/lean_s4/S4ToErdos7Lift.olean` with SHA-256 `8ff29da7ab7235df43f6ef80cd96c90c551126318cd1ea1131ff8efe7527995c` (Codex replay receipt only).

```powershell
lake build 'FormalConjectures.ErdosProblems.«7»'
lake env lean "--root=$packet" -o "$packet/S4ToErdos7Lift.olean" "$packet/S4ToErdos7Lift.lean"
$env:E7_S4_PACKET = $packet
lake env pwsh -NoProfile -Command '$env:LEAN_PATH = $env:E7_S4_PACKET + ";" + $env:LEAN_PATH; lean ("--root=" + $env:E7_S4_PACKET) ($env:E7_S4_PACKET + "/S4ToFormalErdos7.lean")'
```

`#print axioms S4ToFormalErdos7.erdos_7_of_s4_donor` reports `[propext, Classical.choice, Quot.sound]`. AGY's four printed axiom receipts report the same list. The adapter's principal-ideal argument follows the archived `E7Blueprint.Equiv` equivalence.
