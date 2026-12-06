# AGY’s five-colour lift obstruction

The 136-class seed on $323323=7\cdot11\cdot13\cdot17\cdot19$ cannot be turned into a distinct odd cover using only a shared fragment on $P=\{3,5,23,29\}$ and fixed-parent lifts of the seed rows. This holds for arbitrary finite powers of the four auxiliary primes. AGY designed the linear programming obstruction. An independent implementation reproduces its exact upper bound on slack, $-490057/708754200<0$.

## Why one divisor decides the fixed-parent problem

A mixed modulus $ad$ consists of a $P$-smooth label $a$ and a seed divisor $d>1$. Its residue modulo $d$ must be one of the seed classes at that divisor. The independent checker rebuilds the seed and verifies full coverage, at most five classes at each divisor, and the following five parent classes with private points at $d=4199$.

| Parent residue | Private exterior point |
|---:|---:|
| 474 | 113847 |
| 961 | 72344 |
| 3704 | 247246 |
| 3868 | 230614 |
| 3925 | 205477 |

At each private point the Chinese remainder theorem permits every auxiliary residue. Its one parent palette must cover the full complement of the common fragment $F$. The five palettes at this divisor have pairwise disjoint auxiliary labels. Conversely, any five such palettes can be assigned injectively to the parent classes of each divisor. Stripping the $P$-part recovers the original divisor, so copied labels at different divisors cannot collide. The shared fragment has pure auxiliary moduli and cannot collide with any copied label. Thus deciding one five-colour gadget decides all divisor-dependent fixed-parent lifts of this seed.

## Why the linear program applies at arbitrary height

Give one palette the label $1$ and discard that palette’s other labels. The four remaining palettes each need to cover the complement of $F$. Add labels $3$ and $5$ to the repair palettes if missing, each exactly once across the four. Their placements may use one colour or two. Add bare $3$ to $F$ if missing, then normalize its residue to zero. If bare $5$ also occurs in $F$, normalize its residue to zero and pad $F$ with any missing labels among $9,25,23,29$. The padding can only help coverage and is independent of the repair labels. The pure $9$ and $25$ rows then lie in either their excluded first-digit residue or one live first-digit residue, which can be normalized to one. All four padded rows’ exact contribution to the fragment in each active cell follows from the independence of the prime coordinates.

Partition the auxiliary space into mod-15 cells. A row’s mass is its reciprocal modulus, in the uniform law on a common period. The additional rows split by whether their labels contain $3$ only among $3,5$, $5$ only, both, or neither. Remove the two bare labels from these budgets and write $E=(23/22)(29/28)-1$. The geometric series give respective upper budgets
$$
1/6+E/2,\qquad 1/20+E/4,\qquad (1+E)/8,\qquad E.
$$
The four repair palettes share each budget. The fragment has its own copy, debited for each separately counted padded row. The corresponding masses restrict to a given cell by factors $1/5,1/3,1,1/15$ when the cell matches the constrained coordinates. Union bounds then lower-bound the true fragment hole mass and upper-bound the repair mass in each cell. Allow every budget to split into arbitrary nonnegative masses, and maximize a uniform excess $s$ of repair mass above hole mass over all four palettes and active cells. Every actual covering assignment gives feasibility at $s=0$.

The independent checker covers 30 cases without bare $5$ in the fragment and 120 with it. AGY’s original checker also evaluated 360 extra cases with optional $23,29$ flags. The padding argument needs only the 150 cases where those two rows are both included whenever bare $5$ is included. In each case the checker uses SciPy to propose dual coefficients and verifies them with exact rational arithmetic. The combined primal inequalities have coefficient one on $s$, nonnegative coefficients on all other variables, and right-hand side at most $-490057/708754200$. This excludes $s=0$.

## Exterior-independent terminals

If additional terminal rows are allowed and are independent of the seed coordinates, the same bound gives a necessary contribution rather than impossibility. In each mod-15 cell let $t_c$ be the unconditional mass covered by terminals outside the padded fragment. The same linear program with $s=-\max_c t_c$ is feasible for any actual lift because each repair palette may leave only the holes reached by terminals. Therefore at least one cell has $t_c\ge490057/708754200$. If such terminal coverage vanishes in a proposed family, the family cannot succeed. Lifts using larger terminal contributions or changing exterior residues away from their fixed parents remain outside the exclusion.

## Replay

Run `python -B -I -X utf8 outputs/check_agy_five_colour_lift.py` from the workspace with SciPy installed. The independent implementation includes the deterministic seed reconstruction. AGY’s original draft checker `scratch/critiques/kill_q1b_exact_cert.py` was also replayed directly and checked all 510 cases. Its SHA-256 at replay was `5ab6b895ba29179171855cffeed305cde4ed8823389c05258efccf5e25528015`.
