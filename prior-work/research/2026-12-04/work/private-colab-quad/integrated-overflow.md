# Using the mean stage load to charge a deleted 19 class

Consider a pruned cap-four family on a clean first digit at 11. Its reference marginal at (p) is Haar probability conditioned on avoiding the retained pure (p)-power classes. Write (gamma_p/p^e) for a depth-(e) probability upper and (W_p=gamma_p/(p-1)) for the sum over depths. The thresholds at 11, 13 and 17 are zero, so the distribution before prime 19 is the product of those conditioned marginals.

Let (alpha) be the conditional mixed load at 19. For each earlier divisor (m>1) and exponent (ege1), the label (m19^e) appears at most four times. A corresponding class has conditional reference mass at most (gamma_{19}/19^e) when its earlier coordinates match, and zero otherwise. Take expectations of a union bound for these classes. Summing over all earlier divisors and exponent depths gives
[
mathbb Ealphale 4W_{19}((1+W_{11})(1+W_{13})(1+W_{17})-1).
]
Terms with no earlier factor are pure classes and are excluded from the mixed stage. The conditional density after the distortion at 19 is at most (1/(1-min(alpha,delta_{19}))). The chord on ([0,delta_{19}]) bounds that expression by (1+(c_{19}-1)alpha/delta_{19}) everywhere for nonnegative (alpha). Thus on the complement of any preceding-coordinate event (E), the mass of (z) extra bare-19 classes is at most
[
zrac{9}{133}left(1-mu(E)+rac25((1+W_{11})(1+W_{13})(1+W_{17})-1)ight).
]
Here (4W_{19}=delta_{19}=2/7). The argument uses an unconditioned expectation for the correction on the right. No smaller uniform cylinder cap at 19 is asserted.

If (k) is 0 or 1 according to whether one new 17 class is retained, bound the preceding union by
[
v=1-(1-3x/26)(1-u_{17}(y-k))+(3/26),u_{17} h
]
for (x) deleted 13 classes, (y-k) deleted 17 classes, and (h) deleted 221 classes. Use (u_{17}=4/55) for the three-bare pruned family and (4/51) for the four-bare one. The expression (mu(E)+z(9/133)(1-mu(E)+	ext{correction})) is increasing in (mu(E)) for (zle4). Substituting (v) preserves the upper direction. Any 23 events are supported later and can then be added with conditional cap (11/161), multiplying by the complement of the earlier union. Later kernels preserve those marginal event masses.

The exact inventory check applies both pruned deficits to each candidate vector and takes the stronger obstruction. The best worst deficit slack is (-0.0136408067ldots) with five digits and no extra 23 rows. The identical slack holds with six digits if all extra 23 rows can serve only one digit. This excludes the exceptional pair of additional sources with induced labels 23 and 221 under the stated source comparison.
