# A quinary phase collision required in the seven-free case

Suppose a finite covering uses distinct odd moduli greater than one, with least common multiple $Q$. Assume $7\nmid Q$, $v_3(Q)\le3$, and $v_5(Q)\le3$. Among the classes at moduli 25, 75, and 225 that are present, two must prescribe **different residues modulo 25 in the same live residue modulo 5**. A residue modulo 5 is live here if it is outside the class at modulus 5, when that class is present. Each of the three moduli is divisible by 25, so each row prescribes a quinary residue modulo 25 independently of its ternary phase.

## Construct a reference that avoids the rows

Work modulo a padded head of $27\cdot125$. Choose four of the five quinary first digits, excluding the residue of the pure 5 row if it exists. Suppose the claimed collision is absent. In each chosen first-digit branch, the present 25, 75, and 225 rows prescribe at most one distinct second-digit child. Keep four of its five children, excluding that child if specified. Then keep four leaves under each retained child, excluding the pure 125 row if its leaf is there. The resulting 64 leaves avoid the three pure quinary rows and both mixed rows 75 and 225. The uniform law on this set has maximum cylinder masses $(1/4,1/16,1/64)$ at depths one, two, and three. Missing rows place no restriction on the choices.

Independently, take uniform measure on the ternary residues modulo 27 that survive all pure ternary rows. At least 14 residues survive, since the pure rows remove at most $9+3+1$. The cylinder masses are bounded by $(9/14,3/14,1/14)$. The head loss on the product reference is at most

$$
\frac{13}{14}\frac{21}{64}
 -\left(\frac9{14}+\frac3{14}\right)\frac1{16}
 =\frac{225}{896}.
$$

The subtraction removes the full nominal charges of 75 and 225 from the list of upper bounds. Their actual charges are zero on the chosen reference.

## Bound the exterior loss

At each exterior prime $p\ge11$, first condition its pure reference on avoiding the pure $p$-power classes. A positive-depth $e$ cylinder then has mass at most $u_{p,e}=(p-1)p^{-e}/(p-2)$. Apply a distortion kernel, preserving all preceding marginals. For a fibre with hit fraction $\alpha$, the kernel puts mass $(\alpha-\delta_p)_+/(1-\delta_p)$ on its hits and has conditional density at most $c_p=1/(1-\delta_p)$. It therefore suffices to upper-bound the sum of the head loss and the exterior stages.

For each preceding prime, an independent positive integer $D_r$ has tail at $e+1$ equal to the stated head cylinder cap at 3 or 5, and to $c_ru_{r,e}$ elsewhere. These tails dominate actual conditional cylinder probabilities. Replacing coordinates in reverse order by the corresponding nested indicators bounds the hinge expectation by the convex comparison. For $P_p=D_3D_5\prod_{11\le r<p}D_r$, the stage charge is at most $c_p\mathbb E(P_p-1-(p-2)\delta_p)_+/(p-2)$. Here $P_p-1$ counts nonempty preceding divisor words, with at most one row per numerical label, and the summed capacity in the new prime is $1/(p-2)$. Adding all exterior primes only increases the bound. [Dai, Li, Li and Yi, Lemmas 2.1, 2.4, 2.5 and Theorem 2.6](https://arxiv.org/html/2611.15110v1)

The checker uses directed integer arithmetic for the exterior primes through 600,000 and a cubic moment bound for the remaining tail. The schedule and comparison are those in [A small-exponent exclusion for seven-free odd covers](Seven-free-small-exponents.md), with the quinary reference caps above. The finite exterior and tail bounds are approximately 0.745712 and 0.001459. Their exact sum with the head bound is

$$
\frac{1397600979454746756318861703}{1400000000000000000000000000}<1.
$$

This leaves positive surviving mass and contradicts coverage. Run `python -B check_seven_free_quinary_collision.py` to replay the bound. An independent recurrence that drops large-factor paths and bounds their entire possible put contribution gives $34940027337243138248293/35000000000000000000000<1$. Run `python -B check_seven_free_height_3_2_independent.py --avoid-75-225` for that check. The proof imposes a phase condition in the stated branch. It does not rule out the phase configurations that satisfy the collision.
