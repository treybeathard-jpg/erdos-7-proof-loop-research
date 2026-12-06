# A donor needs two effective classes at 121 or two at 169

Consider a cap-four donor with all moduli greater than one and coprime to 210. The fixed rolling comparison forces at least two classes modulo 121 whose first digits survive the bare 11 classes, or at least two classes modulo 169 whose first digits survive the bare 13 classes. The comparison retains all higher pure and mixed powers.

Let $u_p^-$ be the pure Haar cap when there is no effective square class at prime $p$, and $u_p^+$ the saturated pure Haar cap, with $u_p^+-u_p^-=4/p^2$ for $p=11,13$. Write $\eta_p^\pm=(1-u_p^\pm)^{-1}$. With at most one effective square class on each axis, its normalized cylinder multiplier is bounded by

$$
\eta_p\le (1-u_p^--p^{-2})^{-1}
\le\frac34\eta_p^-+\frac14\eta_p^+.
$$

The last inequality uses convexity of the reciprocal at positive survivor mass.

## A shared exact comparator between the two endpoints

The exact early comparison can use the same upward continuation $f(n)$ after 13, through the fixed rolling prefix. All stages of that continuation start at 17 or later. The baseline coefficient $\beta_{13}$ is unchanged because it is evaluated from that same head-free continuation. Both probability factors at 11 and 13 have tails $\eta_p p^{-e}$ before any positive distortion.

For a factor at prime $p$, the mass at one is $1-\eta_p/p$, and each mass at $j\ge2$ is $\eta_p(p-1)p^{-j}$. Thus $\mathbb E[f(D_{11}D_{13})]$ is bilinear in the two multipliers. Its mixed coefficient is a nonnegative sum of the cross increments $f(ij)-f(i)-f(j)+f(1)$ for $i,j\ge2$. The continuation audit checks these increments on the finite table and its affine boundary. If one index lies beyond that boundary, each additional increment in that index is nonnegative by the affine slope. If both lie beyond it, their smallest value occurs with both indices at the boundary. The expectation is also increasing in each multiplier since $f$ is increasing.

The immediate 13-stage term is proportional to $\eta_{11}\eta_{13}$ after averaging. Each separate scalar term beyond the rolling prefix has the same product expectation with an increasing convex hinge in place of $f$. Such a hinge has nonnegative cross increments since $ij-i\ge j-1$ and its increments increase with the starting point. The analytic cubic tail is a positive multiple of the product of the full third moments, each affine and increasing in its multiplier. These terms give a shared exact comparator that is coordinatewise increasing and convex on the diagonal segment between the two endpoint multiplier pairs.

At each endpoint the archived outward arithmetic bounds the exact comparator. Therefore the no-more-than-one branch has coverage upper at most

$$
\frac34\frac{4937916921984279428993}{5000000000000000000000}
+\frac14\frac{2586034510858107796779}{2500000000000000000000}
=\frac{19985819787669053880537}{20000000000000000000000}<1.
$$

The exact strict interpolation uses the two existing endpoint calculations. No new threshold or pure cap was searched. [Low endpoint](S4-effective-square-disjunction.md) · [Saturated endpoint replay](S4-pure17-mass.md)

## Receipt

The shared 13 baseline is $1876350267281898224477/10^{22}$. The finite continuation audit checks 479,710 cross increments and the affine boundary at state 980. The least checked increment is $73942456244161916794919/10^{22}$, and the affine slope is positive.

Native command, exit 0.

```powershell
$archived = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11'
python -B -I -X utf8 work/check-donor-square-convex.py "$archived/check_s4_saturated_rolling.py" "$archived/s4-k4-late-refined.json" work/check-donor-221-branch-native.py outputs/S4-pure-square-disjunction-native.json outputs/S4-pure17-mass-native.jsonl
```

- [Exact directed interpolation receipt](S4-square-convex-native.json), SHA-256 `9d0beacdd5183c6f5cd632a0638a0cc5e21c8f376a74ffcced6d845f77fce603`
- [Exact checker](../work/check-donor-square-convex.py), SHA-256 `1c51cc3a819f913884207ecaf08d5c618ef5e30336f0bcef8edfd6c2c0a1c345`

This is a source-conditional extension. The existence of a donor remains open.
