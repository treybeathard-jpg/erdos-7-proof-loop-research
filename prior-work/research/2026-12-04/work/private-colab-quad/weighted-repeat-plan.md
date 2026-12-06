# Weighted charge for repeated mixed cofactors

For an odd distinct family, fix a set of mixed exterior cofactors containing every cofactor that repeats on a live ternary fibre. For each such cofactor, supply a lower bound $r(d)$ on the ternary level of every original row with that cofactor. If a physical cylinder with cofactor $d$ has probability at most $C(d)$ on every live fibre, the average charge of discarded mixed phases is at most $\sum_d C(d)/3^{r(d)}$.

The empty repeat set gives zero. A single cofactor with $r=0$ recovers the existing bound. If the height is below $r+1$, no row can create an excess. In general at most one original row at a fixed cofactor has level $r$. Removing one phase therefore leaves at most the number of active original rows at levels $r+1$ and higher, even if phases coincide. Bound their average by the existing finite ternary tail lemma, group the union charge by cofactor, and sum the estimates.

Verify this transfer in Lean against the existing library and independently screen the possible pairs under the frozen occupancy estimate. The numerical consequence will remain conditional on the leaf-sensitive occupancy certificate. The pinned Linux publication check remains a separate gate.
