---
type: statement
id: "S-theorem-lcm-1p68e14"
label: LEAN
generated: erdos7-statements
---


# Every odd distinct covering has lcm >= 168,131,152,814,625 = 3^4·5^3·7^2·11^2·13·17·19·23·29; unconditional and Lean-checked.

**Statement.** Every finite covering of Z by residue classes with pairwise distinct odd moduli m_i > 1 has lcm(m_i) >= F = 168,131,152,814,625 = 3^4·5^3·7^2·11^2·13·17·19·23·29, with no hypotheses. Proof: if L < F then cons(L) <= L < F is a certified grid (S-lemma-lcm-grid-certificates); Lemma A transfers its schedule to L and the bridge bounds every truncated sum (S-lemma-lcm-reductions); S-criterion-capped-criterion excludes the covering.

**Scope.** Does not assert a covering with lcm F exists; bounds lcm, not omega. Novelty not certified; not posted. The standalone lcm receipt now passes, with Lean kernel only; comparator and independent kernels were not rerun.

**Label.** LEAN.

**Premises.** [[Erdos7-Library/Statements/S-criterion-capped-criterion]]

**See also.** [[Erdos7-Library/Statements/S-lemma-lcm-reductions]] [[Erdos7-Library/Statements/S-lemma-lcm-grid-certificates]] [[Erdos7-Library/Statements/S-definition-odd-distinct-covering]]

**Implies.** [[Erdos7-Library/Statements/S-value-lcm-floors-superseded]]

**Rules out.** [[Erdos7-Library/Statements/detail/S-theorem-lcm-1p68e14-detail#Rules out|3 exclusions]].

**Do not redo.** Do not exclude lcm values below F (1.68e14) by search, new or grid certificates, Shearer scans or exact solvers; everything below F is settled in Lean.

**Open edge.** Whether any schedule gives T(F,δ) < 1 is open; otherwise raising the bound past F needs information the one-cap-per-prime criterion does not see (S-dead-end-lcm-method-stops-at-f).

**Conflicts.** [[Erdos7-Library/Statements/detail/S-theorem-lcm-1p68e14-detail#Conflicts|Conflicts details]].

**Sources.** [[Erdos7-Library/Statements/detail/S-theorem-lcm-1p68e14-detail#Sources|19 citations]]; 2 record rows.

[[Erdos7-Library/Statements/detail/S-theorem-lcm-1p68e14-detail|Detail]].
