# An exact whole-period repair experiment for AGY’s seed

The candidate uses shared and fixed-parent nonfresh rows on auxiliary period 675 and the 136-row donor seed on period 323323. A greedy exact donor-mask calculation selected 11 shared rows and 325 nonfresh rows. Every nonfresh donor congruence belongs to its assigned original seed parent. This is a concrete incomplete covering system.

On the final experiment period $259{,}086{,}115{,}913{,}625$, the checker obtains the following exact counts. It keeps each donor residue as a bit in a finite mask. Two auxiliary residues share a computation only when their nonfresh mask and all relevant fresh classes are identical. The earlier stages are measured on this common period to make the counts comparable.

| Rows included | Uncovered residues | Uncovered fraction |
|---|---:|---:|
| Shared and nonfresh | 12,160,155,353,985 | 4.693480% |
| Plus the original 31 and 37 packets | 10,628,167,604,985 | 4.102176% |
| Plus the 498 mixed product rows | 10,619,211,326,310 | 4.098719% |
| Plus the 72 exact slice-repair rows | 10,338,905,413,887 | 3.990529% |
| Plus the 75 disjoint three-child repair rows | 10,285,960,966,072 | 3.970093% |

The final family has **1,141 distinct odd numerical labels**. The two separate fresh packets come from the previously verified eight-private-point fixture. All statistics here count every donor residue and every fresh-coordinate pair. [Earlier local fixtures](AGY-private-crossing-fixtures.md)

## Two labelled repairs

After the original separate fresh packets, auxiliary residues $y\equiv6$ or $21\pmod{45}$ are the easiest incomplete residues on the eight private points, with 348 distinct missing fresh pairs and 1,468 private-point and fresh-pair incidences each. The available mixed labels $31\cdot37\cdot a\cdot d$, $a\mid45$, $d\mid323323$, number only 192. A row covers just one fresh digit pair. The same obstruction holds at finite higher powers of 31 and 37 with unchanged auxiliary and donor inventories, since the total fresh Haar capacity $192/(30\cdot36)$ is less than the needed $348/(31\cdot37)$. A larger packet at $a\mid5175$ uses 498 mixed rows and covers all the missing pairs for those eight private points at $y\equiv6\pmod{5175}$. It does not complete the rest of the donor set there. [Mixed product packet](agy-4199-mixed-product-fixture.json)

The separate slice repair works on **all donor residues**. At $y\equiv179\pmod{675}$, after the core and original 31/37 packets, the two packets leave open 441,629 pairs $(x,z_{31})$ whose 37-fibre is still incomplete. Using only previously unused first-power labels $31ad$ with $a\mid675$ and $d\mid323323$ gives capacity at most 348,837, even if each such label can independently choose its largest donor block. This incidence obstruction is for 31-only additions to the original two packets, prior to the mixed product packet. The 72-row refinement uses unused labels $31ad$ with $a\mid10125$. It covers **every** donor and fresh-coordinate pair at $y\equiv179\pmod{10125}$, even without the mixed product packet. The same slice is open before this refinement. [Slice-repair labels](agy-full-slice-179-q31.json)

A second repair packet uses no numerical label from any preceding packet. It closes all three children of $y\equiv179\pmod{46575}$ modulo $139725$. Of its 75 rows, 63 have auxiliary parts dividing 46575 and contribute to all three children. The other 12 are assigned to individual children using distinct auxiliary labels that do not divide the parent modulus. Two children still had full-system holes after the preceding slice repair. Neither packet claims to close the broader original $y\equiv179\pmod{675}$ cell. [Recursive repair rows](agy-recursive-parent-179.json)

## Closing one original 675-cell with shared auxiliary rows

The frozen 1,141-row family fully covers every donor and fresh residue on just $9/115$ of the finer auxiliary residues inside the original $179\bmod675$ cell. Add the three shared auxiliary-only classes $17\bmod81$, $44\bmod405$, and $1529\bmod2025$. Their restrictions to the original cell are its three disjoint children, represented by $179+675j$ for $j=0,1,2$ modulo $2025$. Thus they close the entire original cell across every donor and fresh residue. These numerical labels were unused and divide the old period. The new family has 1,144 labels and 10,061,991,019,575 holes on that period, compared with 10,285,960,966,072 before the addition. The number of fully closed original cells increases from 487 to 488.

Three rows are necessary when adding only shared auxiliary classes while fixing all previous rows. Each eligible unused modulus $a$ fails to divide 675 because all 11 nontrivial divisors already occur. One class then reaches at most $\gcd(a,675)/a\leq 1/3$ of the coarse cell on the auxiliary primes $3,5,23,29$. Two rows cannot cover the $106/115$ of auxiliary fibres on which at least one donor and fresh tuple remains unhit. The three-row packet extends the auxiliary palette. The question of repairing this coarse cell using only fresh labels on the frozen auxiliary setup remains separate.

## An entire original auxiliary cell cannot be repaired from the frozen inventory

Freeze the final row family and continue to use only the fresh primes 31 and 37. Allow any additional positive fresh powers and arbitrary auxiliary powers on $\{3,5,23,29\}$, keeping the donor primes squarefree. A new row still has one numerical label and may choose any phase. There is a coarse obstruction at $y\equiv358\pmod{675}$, uniform across every future auxiliary refinement.

At that cell, let $M_{31}(x)$ and $M_{37}(x)$ be the numbers of missing digits at donor point $x$ after the core and the two original single-prime packets. Restrict to their jointly incomplete donor points. For each donor divisor $d$, a 31-axis row can reach at most the maximum of $\sum M_{37}(x)$ over one donor residue class modulo $d$, ignoring its own additional 31 phase restriction. A 37-axis row likewise uses $M_{31}(x)$. A mixed row uses the maximum number of jointly incomplete donor points in one such class. These are upper bounds measured before the later packets and so also bound the gains after those packets.

In the uniform law on any further refinements of this coarse cell, the maximum conditional mass of one auxiliary class modulo $a$ is $\gcd(a,675)/a$. Its sum over every auxiliary label factors as $\prod_p(v_p(675)+1+1/(p-1))$ over $p\in\{3,5,23,29\}$. The fresh first-digit slice contributes geometric sums $31/30$, $37/36$ or their product in the corresponding incident-digit units. Remove every already-used label from these sums. The resulting upper bound on all additional relief at the coarse cell is $299699808923063/4533760$. The exact remaining deficit of the frozen rows, in the same units averaged over auxiliary refinements, is $1659984018/23$. The positive gap $27516240705097/4533760$ rules out full repair of this entire coarse cell using just unused labels on the two existing fresh axes. The analogous bound does not contradict covering the original $179\bmod675$ cell.

## Replay

Run `python -S -B -I -X utf8 check_q1b_full_candidate.py`. The checker verifies the fixed-parent assignments, all label distinctness, the exact before-and-after counts and the closed slice. [Core row data](agy-physical-candidate-core.json) · [Whole-period replay](check_q1b_full_candidate.py)
