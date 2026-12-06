# The case of exactly two repeating mixed cofactors

Suppose a finite distinct odd cover has exactly two mixed exterior cofactors that repeat on live ternary fibres anywhere in the system. Then one is 35. The other, $e$, is one of 55, 65, and 77. The cover contains the original moduli $3,35,105,e,3e$. The rows at 35 and 105 prescribe different residues modulo 35, and the rows at $e$ and $3e$ prescribe different residues modulo $e$. The rows at 105 and $3e$ use the **same surviving residue modulo 3**. Every live ternary leaf extending that digit witnesses both repeats.

This is a conditional restriction on actual moduli and ternary phases. It leaves compatibility between the exterior phases of the two families open, as well as the existence of any such cover. Definitions and the retained-plus-pure comparison are in the [all-height argument](All-height-common-fibre-ladder.md).

## The four comparisons

Let $Y$ be the live ternary fibres, and $A_d$ the number of discarded mixed phases of cofactor $d$, averaged uniformly over $Y$. Each extra phase can be charged to a positive ternary level, so $A_d\le 1$ because those levels have aggregate ambient mass at most $1/2$ and $Y$ has ambient mass greater than $1/2$. With exactly two repeating labels the other labels have no extra phases. Thus the sum over those two labels of $c(d)A_d$ must be at least

$$
1-B_{\rm ladder}
=\frac{2770295073531592909586161193993}{32855495400000000000000000000000},
$$

where $c(d)$ is the saturated mixed-cylinder cap at label $d$.

1. **Labels.** The sum of the two label caps must meet the residual. The two highest caps apart from 35 are $1/26$ at 55 and $176/5265$ at 65, which sum to $757/10530$, below the residual. With 35, the other cap must be at least
   $892838193531592909586161193993/32855495400000000000000000000000$.
   The complete roster at or above this threshold, ranked by cap, is $(35,2/35)$, $(55,1/26)$, $(65,176/5265)$, and $(77,45/1456)$.
2. **Original modulus 3.** If modulus 3 is absent, higher pure ternary rows leave ambient live mass at least $5/6$. Then each $A_d\le3/5$, and the mix charge is at most $(3/5)(2/35+1/26)=261/4550$, below the residual.
3. **Original level-zero and level-one pairs.** If a label lacks either row, the two rows have the same exterior phase, or their common ternary digit has no live descendant, levels zero and one create no extra phase on $Y$. The label's extra count is bounded by the number of active levels at depth at least two. Their ambient sum is at most $1/6$, so its $A_d\le1/3$. The largest payment with one such reduced load and two distinct labels is $2/35+(1/3)(1/26)=191/2730$, below the residual.
4. **Shared surviving digit.** If the two level-one rows use different live digits, the two level-zero/one pairs charge at most one extra phase in total per live leaf. Each tower's higher levels can contribute another $1/6$ in ambient mean, regardless of how the later repeat supports overlap. Hence $A_{35}+A_e\le1+(1/3)/\lambda(Y)\le5/3$, with each load at most one. This bounds the mix charge by $2/35+(2/3)(1/26)=113/1365$, below the residual. Both level-one rows therefore use the same surviving digit.

## Exact roster replay

The checker enumerates all mixed labels with a product cap at least the partner threshold. Saturated first-depth caps for primes through 60,000 are exact. Above that limit, the logarithmic bare cap gives pure survivor mass above $4/5$ and the frozen tail threshold gives a first-depth cap below $3/p$, already less than the partner threshold. All first-depth caps are below one. In the finite search an added prime reduces the cap, and increasing the exponent at $p$ divides its current factor by $p$, so threshold pruning covers all powers.

The private Colab CPU run reused the frozen 486-corner result as an input. A first assertion detected that the former cap for 77 had been carried over from the pre-ladder schedule. The corrected exact enumeration on the same runtime confirms $45/1456$, with the same roster of labels. The replay exited 0 and Colab confirmed termination. Astra reviewed the proof and replayed the one roster implementation. The frozen ladder input has separate independent verification. [Standalone exact checker](check_two_global_mixed_cofactors.py) · [Hosted receipt](Exactly-two-global-mixed-cofactors-Colab.json)


AGY subsequently reproduced the four-label roster, partner threshold and all four strict margins with a separate standard-library implementation, exit 0. Its replay uses the same frozen ladder total. [Independent source and receipt](obsidian://open?vault=2735a148355918c8&file=Foundry%2FErdos7%2FResearch%20handoffs%2FAGY-Neon%2F2026-12-03%20Exactly%20two%20global%20mixed%20cofactors)
