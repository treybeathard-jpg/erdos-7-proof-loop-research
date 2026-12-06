# Two effective 121 classes share an 11 digit in the three-bare-17 branch

Under the archived rolling comparison, a cap-four donor with exactly three bare classes at 17 must have two distinct classes modulo 121 that have the same live residue modulo 11. A live first digit avoids the four bare 11 classes. The test allows all four effective 221 classes, all four 2431 classes, arbitrary mixed moduli, and every higher prime exponent.

## A reference law for the nonclustering hypothesis

Suppose each live first digit contains at most one effective class modulo 121. Inside a given first digit the latter class has relative Haar mass at most $1/11$. All higher pure powers in that digit together have relative mass at most

$$
4\sum_{e\ge3}11^{-(e-1)}=\frac4{11\cdot10}.
$$

The survivor fraction in each live digit is therefore at least $48/55$. This bound uses the entire higher-power allowance in the selected digit. It holds with absent levels, overlaps, and square classes lying in bare-deleted digits. Literal degree-one through degree-five controls place the deletions disjointly and reach the finite-depth upper. A negative control with two square classes in one digit violates the proposed cylinder cap.

Give each of the seven live first digits probability $1/7$, then use normalized Haar on its pure-power survivors. A cylinder of depth $e\ge2$ lies in one live digit and has normalized mass at most

$$
\frac17\frac{11^{-(e-1)}}{48/55}=\frac{605}{336}\,11^{-e}.
$$

The one-axis nested comparison accepts any decreasing profile of probability caps, so the first cap $1/7$ and the positive geometric deeper caps can be used together. The starter factor has first moment $779/672$ and cubic moment $11239/4800$. The other axes use the same product pure-survivor law and fixed thresholds, including the physical pure-17 cap $13/68$. This changes the reference probability on 11 itself. [Weighted nested comparison and product stages](https://arxiv.org/html/2611.15110v1#S2)

## Directed rolling result

The no-past continuations are unchanged, since the reference change is confined to the already processed first axis. The native replay captured the same directed continuation through 16,000 and integrated the new positive depth law. The original saturated 11 law reproduces the prior ordinary prefix exactly.

For the scalar remainder after that prefix, the new starter is pointwise bounded by $121/112$ times the old starter. All later scalar factors are unchanged, so the same ratio applies to each nonnegative remainder charge. For the analytic tail the full cubic moment instead improves by the exact ratio $11239/11408$. These give

$$
\begin{aligned}
U&=\frac{4891868182371915396789}{5000000000000000000000}
+\frac{8007138356234678719619}{1120000000000000000000000}
+\frac{299544746624294261456117}{114080000000000000000000000}\\
&=\frac{394547977008674368804622967}{399280000000000000000000000}<1 .
\end{aligned}
$$

This conditional arithmetic exclusion uses the ordinary rolling comparison. The separate extraction argument for the three-effective-221 branch is unnecessary here. The four-bare-17 branch is outside this calculation.

## Reproduction

The prior-art check included the fixed pure-7 adaptive-law barrier and the live-root prime replacement result. The first retains a different head and tail objective. The second normalizes bare live roots for a different comparison. The present test uses balanced root weights with a physical upper on higher pure deletions, and preserves the frozen small-prime schedule.

Native command, exit 0.

```powershell
$archived = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11'
python -B -I -X utf8 work/check-donor-121-clustering.py "$archived/check_s4_saturated_rolling.py" "$archived/s4-k4-late-refined.json" work/check-donor-221-branch-native.py outputs/S4-pure17-mass-native.jsonl
```

- [Exact native result](S4-121-clustering-native.json), SHA-256 `06a88f8cf0a184d8e5ebbc4ba8d4ed36b07cd966604372bb28676e9aff4aca76`
- [Replay checker](../work/check-donor-121-clustering.py), SHA-256 `e779b492b211d1efc1edf4fa617101c5e0f51ddbb51eb5f91878da26f8843879`
- [Fixed three-bare-17 input](S4-pure17-mass-native.jsonl), SHA-256 `23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794`

Cross-family review of this physical reference-law application remains pending. Donor existence and Erdős #7 remain open.
