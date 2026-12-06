# CRT coordinate histories and physical prefix transport

For exterior period M ≠ 0 and prime cut q, the finite history encoding in PhysicalHistoryCaps.lean records x mod j^v_j(M) for every natural j<q. PhysicalCRT.coords exposes the CRT coordinate at each prime factor of M. Prove that two exterior points have equal encoded histories exactly when their CRT coordinate tuples agree at primes <q. Indices outside primeFactors are redundant, as their exponent is zero and the modulus is one. The statement includes M=1 and q=0.

For a projected cofactor d dividing M, its coordinate component at prime q corresponds exactly to the signed integer congruence at q^v_q(d). Thus an encoded history cell with a witness is the pullback of the corresponding earlier-axes cell, and their intersections with the component event have identical weighted masses. An encoded history value without a witness gives two zero masses.

Transport joint/earlier-history cap inequalities from the law on PhysicalCRT.Axes M to the pulled exterior law. The existing disintegration and numerical product theorems then give the averaged exceptional bound ≤2/35 on canonical physical rows. The proof uses the same transported law throughout. The remaining quantitative obligation is the actual kernel construction satisfying those local inequalities on the axes, with the correct transported full law—not a new bound on conditional products.

