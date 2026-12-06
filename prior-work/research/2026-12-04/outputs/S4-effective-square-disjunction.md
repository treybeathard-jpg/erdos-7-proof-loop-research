# A donor needs an effective class at 121 or 169

Under the archived rolling comparison, a finite cap-four donor with every modulus greater than one and coprime to 210 must have an actual class at 121 or 169 whose first digit survives the bare classes at its prime. This is a placement requirement on an actual pure square. The period divisibilities $11^3\mid Q$ and $13^2\mid Q$ allow both primes to attain their exponents through mixed rows.

If every class at 121 or 169 were absent or contained in one of the respective bare 11 or 13 classes, the pure Haar union caps would be

$$
u_{11}=\frac4{11}+\frac4{121\cdot10}=\frac{222}{605},\qquad
u_{13}=\frac4{13}+\frac4{169\cdot12}=\frac{157}{507}.
$$

These sums retain every higher pure power. Arbitrary mixed exponent patterns remain allowed. The normalized 11 starter has cylinder multiplier $605/383$, and the 13 mixed-load denominator is $12(1-u_{13})=1400/169$. Both factors enter the full first and cubic moments. The upper uses the unchanged depth-two lower baseline scheme and the same frozen thresholds, with directed rolling prefix through 16,000, scalar suffix through 300,000 and the infinite tail. The result is

$$
\frac{4937916921984279428993}{5000000000000000000000}<1 .
$$

The calculation concerns only the branch with both effective square counts zero. The source-conditional implication leaves the donor question open.

Native command, exit 0.

```powershell
$archived = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11'
python -B -I -X utf8 work/check-donor-pure-square-disjunction.py "$archived/check_s4_saturated_rolling.py" "$archived/s4-k4-late-refined.json"
```

- [Exact native result](S4-pure-square-disjunction-native.json), SHA-256 `c444fd72b844cd4364935fea510ea9d993dcc87d8d1c5ac90e84f006aed482bd`
- [Replay checker](../work/check-donor-pure-square-disjunction.py), SHA-256 `b638532d753c4ce2ecec10585fb1f1bb2faf6e58e46e38d116d18ee66f4554eb`
- [Frozen rolling core](../../2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11/check_s4_saturated_rolling.py), SHA-256 `7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27`
- [Frozen schedule](../../2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11/s4-k4-late-refined.json), SHA-256 `1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a`
