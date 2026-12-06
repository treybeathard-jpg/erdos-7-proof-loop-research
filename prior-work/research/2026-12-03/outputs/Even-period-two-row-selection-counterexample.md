# A full even-period counterexample to two-row ternary selection

A covering system can cover every integer and still admit no exterior cover obtained by keeping at most two of its own projected rows per exterior modulus. The counterexample has one row at every nontrivial divisor of $Q=12{,}546{,}293{,}760$. Its period is even. The odd-period question remains open.

Write $Q=9B$ with $3\nmid B$. The row of modulus $3^i d$ projects to its residue class modulo $d$, for each $d>1$ dividing $B$. A selection can keep at most two projected rows per $d$. This construction disproves the selection property on full inventories, the class tested in the earlier finite experiment. [Earlier comparison and finite results](Claude-Code-Erdos7-comparison.md)

## Construction

Take $B=2^{14}\cdot5\cdot7\cdot11\cdot13\cdot17$. Let $S$ be the exterior CRT tuples with dyadic coordinate zero and every coordinate at the other five primes in $\{0,1,2\}$. The five primes $p=5,7,11,13,17$, in that order, correspond to ternary leaves $t_p=1,4,2,5,8$.

- For $1\le i\le14$, use $2^{i-1}\bmod2^i$. The first nonzero binary digit determines a row, so these rows cover all points off the dyadic-zero fibre.
- On the dyadic-zero fibre, for each prime $p$ and each digit $j=3,\ldots,p-1$, use the row with modulus $2^{j-2}p$ that is zero modulo $2^{j-2}$ and $j$ modulo $p$. These rows cover every exterior point on this fibre outside $S$.
- Use pure rows $0\bmod3$ and $7\bmod9$. For each $p$, use $0\bmod p$, the row at $3p$ with exterior digit 1 and ternary digit $t_p\bmod3$, and the row at $9p$ with exterior digit 2 and ternary leaf $t_p$. Over $S$, an exterior digit 0 covers the whole ternary fibre. Otherwise, on either live ternary branch, a digit 1 belonging to that branch covers the branch. If there is none, every prime assigned to that branch has digit 2 and the branch is covered leaf by leaf.

These 69 rows already cover every integer with distinct numerical labels. To fill the inventory, give every missing row the same exterior phase as the existing level-zero row for its cofactor, when one exists. For a new even cofactor choose phase 1 at all levels. For a new odd cofactor choose phase 3 at all levels. The new even cofactors then miss dyadic zero, and the new odd cofactors require digit 3 at one of the five primes. The pure ternary rows already occur. Filling out the inventory gives 1,439 rows. Exactly five cofactors offer three distinct phases, and every other cofactor offers one. Only the five groups of three phases can hit $S$.

Any choice of two rows from each of those five groups omits one phase in each coordinate. The resulting tuple belongs to $S$ and escapes the selection. Selecting fewer rows cannot help. Hence the full inventory covers the integers, and every allowed selection leaves an exterior hole.

## Exact replay

The checker verifies all 16,384 dyadic residues, all 85,085 residues of the odd exterior factor in the terminal fibre, all 2,187 points over $S$, and all 243 maximal choices of the projected groups that can hit $S$. Each choice leaves exactly one point of $S$ uncovered. It also reconstructs and checks the full numerical inventory. These cases exhaust the period without iterating over all $Q$ residues. [Exact checker](check_claude_even_collapse_counterexample.py)
