# A small-prime mixed class on every live 11 digit

Consider a finite cap-four covering by moduli greater than one and coprime to 210. For every digit modulo 11 avoided by the bare 11 classes, the fixed scalar comparison forces an actual mixed row on that digit whose modulus $m$ satisfies

$$
11\mid m,\qquad P^+(m)\le997,\qquad \Omega(m)\le6.
$$

Here a mixed row has at least two distinct prime factors, and $\Omega(m)=\sum_p v_p(m)$. In particular the witness has $m\le11\cdot997^5=10835987034452327$. There are seven surviving first digits when the prior bare-11 necessity is imposed. The same witness row cannot serve two different digits. Each witness can be required to have a point missed by all pure-power rows and all 11-free rows. If no bounded witness on the digit had such a point, all bounded witness rows there could be deleted at once, since the fixed collection of pure and 11-free rows already covers them. These constraints concern local placement and a bounded actual modulus. All prime powers and exterior primes remain allowed in the other rows.

## Fixed-digit comparison

Fix the live digit and restrict the 11 coordinate to it, deleting all pure prime-power rows from their own axes. The 11 digit survives with Haar mass at least

$$
\frac1{11}-\sum_{e\ge2}\frac4{11^e}=\frac3{55}.
$$

The probability cap at depth one is one. At depth $e\ge2$ the normalized cap is $(55/3)11^{-e}$. The one-coordinate nested comparison accepts arbitrary marginal caps in $[0,1]$. Apply its reverse-coordinate proof using this clipped cap profile at 11 and the original geometric caps everywhere else. Consequently the nested 11 factor has probability one of being at least two and has full moments $\mathbb E D_{11}=13/6$ and $\mathbb E D_{11}^3=3443/300$. All other axes keep their original pure-power survivor laws and original scalar density factors.

If the digit has no mixed 11 row with greatest prime at most $P$, the stages up to $P$ contribute exactly the usual padded scalar comparison with their 11 columns absent. This uses $D_{11}=1$ for these stage charges only. The stages strictly above $P$ instead use the full fixed-digit 11 law. The actual distinguished law on 11 is the same for the entire calculation. The two formulas exploit different stage inventories under that law. The directed check preserves the full conditional cubic moment for the infinite tail beyond 300,000. [Scalar comparison and infinite tail](https://arxiv.org/html/2611.15110v1#S2)

| Cutoff $P$ | Exact pure-absence splice upper |
| ---: | ---: |
| 31 | $7660281504138789987923/2500000000000000000000$ |
| 97 | $9847712536384331627921/5000000000000000000000$ |
| 157 | $15640230399636371130143/10000000000000000000000$ |
| 997 | $2073582661844360133509/2500000000000000000000$ |
| 3,001 | $3259419764323628295057/5000000000000000000000$ |

The bound at 997 is about 0.829433. It rules out absence of all such mixed rows on the fixed digit.

## Degree localization at the same prime cutoff

Suppose instead that the digit has no such row with total degree at most $h$. Mixed rows divisible by 11 at earlier stages can still occur with $\Omega(m)\ge h+1$. For $b\ge0$, the positive-part map satisfies $(a-\delta_q+b)_+-(a-\delta_q)_+\le b$. Thus the stage inequality $g_q(\alpha_q)\le g_q(a)+c_qb$ holds whenever $a+b$ bounds the full current load and $b$ bounds the high-degree load. This split is evaluated under the same physical distorted measure. Its earlier marginal density cap $c_p$ is uniform in the actual previous loads. Each added row therefore has a conditional cylinder product upper using the earlier distorted cap on each earlier coordinate and the current pure-survivor cap multiplied by $c_q$. [Distortion and scalar hinge](https://arxiv.org/html/2611.15110v1#S2)

Set $P=997$, $t=2$ and $\gamma_p=c_p(p-1)/(p-5)$ for $p\ge13$. A sum over the moduli of high degree gives the additional upper

$$
4 t^{-h-1}
\left(t+\frac{55}{3}\frac{t^2}{11(11-t)}\right)
\prod_{13\le p\le P}\left(1+\frac{\gamma_p t}{p-t}\right).
$$

The factor in parentheses sums the 11 coordinate weights with the capped first depth. The product ranges over primes. Each degree at least $h+1$ dominates its unweighted term by the chosen power of $t$. The unrestricted product also includes pure high powers, which increases the upper. The 163-prime product is evaluated exactly. At $h=12$ the added charge is below 0.023567. The same generating value multiplied by four gives the $h=10$ bound. Its sum with the splice is approximately 0.923698 and is strictly below one on exact rationals.

The stronger degree-six bound computes the exact tail of the positive series

$$
C(t)=\left(t+\frac{55}{3}\frac{t^2}{11(11-t)}\right)
\left[\prod_{13\le p\le997}\left(1+\frac{\gamma_p t}{p-t}\right)-1\right].
$$

The bracket discards pure 11 powers. The upper for all earlier mixed rows of degree at least seven is $4(C(1)-\sum_{j=0}^6[t^j]C(t))$. Every degree at most six is obtained by truncated rational coefficient multiplication, and $C(1)$ sums the full infinite-height product. The resulting added charge is about 0.1239694, with total about 0.9534025 and an exact strict certificate. Degree five gives an upper above one under the same direct sum.

## Receipts

All three commands exit zero under native Windows.

```powershell
$archived = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11'
python -B -I -X utf8 work/check-donor-live11-localization.py "$archived/check_s4_saturated_rolling.py" "$archived/s4-k4-late-refined.json"
python -B -I -X utf8 work/check-donor-live11-degree.py outputs/S4-live11-localization-native.json "$archived/s4-k4-late-refined.json"
python -B -I -X utf8 work/check-donor-live11-exact-degree-tail.py outputs/S4-live11-localization-native.json "$archived/s4-k4-late-refined.json"
```

- [Exact scalar splice](S4-live11-localization-native.json), SHA-256 `619da70f515a11a367dcc4464d8189b821dbe4039f12b3c3966b9e1be9c63e30` · [Checker](../work/check-donor-live11-localization.py), SHA-256 `c1c0b1c1e1461ae55875bbb6cce5a14859907a315e2dfa6ad48346310f16f615`
- [Exact degree tail](S4-live11-degree-native.json), SHA-256 `2d8ec9003e5a46043f5fde0a50661442cabff59ac79a5dae1cfbe949be4f708b` · [Checker](../work/check-donor-live11-degree.py), SHA-256 `083a85d8081a81c959d0821282cf79d853fc3553d3359260e760af83dc3ab900`
- [Degree-six exact coefficient replay](S4-live11-exact-degree-native.json), SHA-256 `292e669e858add6739bf15e776837444d58ee2a180e96e77d9ed973350d6519a` · [Checker](../work/check-donor-live11-exact-degree-tail.py), SHA-256 `9a1a8b003aa7f8ad29ec477d70519716ef9f1a665b9c712dacdf61567121bc9b`

The scalar code independently reproduces the directed ordinary-starter charge on the first fifteen stages. The localization remains a source-conditional arithmetic result pending cross-family review. The donor and Erdős #7 remain open.
