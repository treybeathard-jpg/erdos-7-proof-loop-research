# A canonical masked-union test on a 191-row fixture

The exact comparison on this fixture gives

$$
J=\frac{895441984777}{1505806848000}=0.594659259231234\ldots <1.
$$

The fixture therefore passes the proposed canonical strict-inequality test. Its 191 distinct odd moduli have LCM $11{,}486{,}475=27\cdot25\cdot7\cdot11\cdot13\cdot17$. They leave exactly 655,776 ordinary residues uncovered. This verifies one specimen. A proof for arbitrary covering families remains open.

## Canonical law

For each of the 14 live residues $t$ modulo 27, project every active original class with modulus $3^i d$ onto its residue modulo $d$. A leaf is live if it avoids all classes with a pure ternary modulus. For a fixed numerical $d$, process distinct projected phases by the first active ternary depth at which they occur. For mixed $d$, retain the first phase. For pure exterior powers, retain the first phases up to the cap in the table, applied separately at each exponent. Treat the other distinct phases as discarded. The reference exterior law is Haar measure conditioned on avoiding the retained pure phases, a product of uniform laws on the five surviving prime-power axes.

| Prime | Bare cap | Cap at higher exponents | Distortion threshold |
| ---: | ---: | ---: | ---: |
| 5 | 1 | 1 | 0 |
| 7 | 2 | 2 | 0 |
| 11 | 3 | 2 | $1/9$ |
| 13 | 3 | 3 | $2/11$ |
| 17 | 3 | 3 | $1/5$ |

Use the retained mixed rows in ascending order of their greatest prime. At the $p$ stage, for each earlier-axis prefix, let $n$ be the number of permitted values of the $p$ coordinate and $k$ the number hit by the retained mixed union at that stage. With $\alpha=k/n$ and stage threshold $\delta$, give the hit set total mass $(\alpha-\delta)_+/(1-\delta)$, uniformly among its $k$ elements. Spread the rest uniformly over the other $n-k$ elements. Empty parts have mass zero. Each such transition has mass one and preserves the earlier marginal.

## Two exact evaluations

For a live leaf, let $R_p$ be the retained mixed union whose greatest prime is $p$, set $R=\bigcup_p R_p$, and let $D$ be the union of discarded pure and mixed phases. Write $H$ for the genuinely uncovered exterior points of the original fixture at that leaf. Under the conditioned, distorted law $\mu_t$, the retained pure phases have zero mass. The calculation checks that the actual covered set within the reference support is $R\cup D$. Hence

$$
\sum_p\mu_t(R_p)+\mu_t(D\setminus R)
=1-\mu_t(H)+\left(\sum_p\mu_t(R_p)-\mu_t(R)\right).
$$

The weighted hole term and the retained-stage overlap on the right average, respectively, to

$$
\frac{6714160899073}{16563875328000}=0.405349639871003\ldots,
\qquad
\frac{8999}{1011225600}=0.000008899102238\ldots.
$$

The exact difference $1-J$ is $610364863223/1505806848000$. This is a substantial margin for this fixture. Every actual hole is an unhit point at every retained stage. At a prefix with reference hit fraction $\alpha$, the kernel multiplies the unhit point density by $1/[1-\min(\alpha,\delta)]\ge1$. Thus every ordinary hole remains positive under the conditioned, distorted law, and its total mass is at least its mass under the conditioned reference. In a genuine cover the hole term would vanish, leaving $J$ at least one. Extending this test into a proof would require a uniform argument that the holes outweigh the stage overlap under the canonical law.

## Reproduction

The checker constructs the actual CRT residue masks and uses integer numerators with common rational denominators for each probability transition. It verifies normalization of every prefix and leaf, verifies the stage masses again after all later transitions, and compares both expressions for $J$ on each leaf. An independent stride count on the original integer period verifies the ordinary hole count and its per-fibre decomposition. NumPy is used for array operations with Python arbitrary-precision integers, so the reported rationals use exact arithmetic.

The recorded local run exited 0 in 0.262 seconds. The canonical result checksum is **acfd698de6a5bdcb432c4938306ec1f1896256a1533cdff6edd4705112a9b340**. [Frozen fixture](erdos7-191-row-fixture.json) · [Exact checker](check_191_canonical_masked_union.py) · [Machine-readable receipt](191-canonical-masked-union-receipt.json)

```powershell
py -B -I -X utf8 outputs/check_191_canonical_masked_union.py
```
