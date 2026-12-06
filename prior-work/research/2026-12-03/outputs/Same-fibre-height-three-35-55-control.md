# A height-three control with repeats on disjoint fibres

One partial head gives a mean cap-weighted debit of $3233/43120$, exceeding the saved AGY allowance $1-B_{\mathrm{occ}}$. None of its live ternary fibres has repeats at both 35 and 55.

| Modulus | Original residue | Ternary condition | Exterior residue |
| ---: | ---: | --- | ---: |
| 3 | 0 | $0\bmod3$ | |
| 9 | 1 | $1\bmod9$ | |
| 27 | 4 | $4\bmod27$ | |
| 35 | 0 | All leaves | 0 |
| 105 | 71 | $2\bmod3$ | 1 |
| 315 | 212 | $5\bmod9$ | 2 |
| 945 | 248 | $5\bmod27$ | 3 |
| 55 | 0 | All leaves | 0 |
| 165 | 1 | $1\bmod3$ | 1 |
| 495 | 277 | $7\bmod9$ | 2 |
| 1485 | 223 | $7\bmod27$ | 3 |

The moduli are distinct and have least common multiple $27\cdot385=10{,}395$. Of the 27 ternary leaves, 14 survive the pure rows. The nine live leaves with first digit 2 are the only ones where 35 repeats. The five live leaves with first digit 1 are the only ones where 55 repeats. Phase 0 is always active for each cofactor. The additional phase incidences total $9+3+1=13$ for 35 and $5+3+1=9$ for 55. Thus the uniform live-leaf mean is

$$
\frac{(2/35)\,13+(3/88)\,9}{14}
=\frac{3233}{43120}
> 1-B_{\mathrm{occ}}
=\frac{56591094303414705254388176283409}{903526123500000000000000000000000}.
$$

The exact difference is $78066878394847063219282766016137/6324682864500000000000000000000000$. This retires the direct extension that charges both towers at their uniform cylinder caps and relies on disjoint repeat fibres alone to fit the saved slack. The debit uses upper caps for each extra phase. Actual covered mass may be smaller, and the partial head leaves holes. The question of whether an actual odd cover requires two repeats on one common live fibre remains open. [Source for the saved allowance](AGY-task-1242-occupancy-receipt.txt) · [All-height argument with possibly different fibres](Two-repeated-mixed-cofactors.md)

## Replay

The standalone checker reads one table, verifies all 27 leaves, and compares the fractions exactly. [Checker](check_same_fibre_h3_35_55_control.py)

```powershell
python -B -I -X utf8 outputs/check_same_fibre_h3_35_55_control.py
```

**MEASURED, one implementation.** Exit code `0`. Checker SHA-256 `08372e7b2786863166274299c262ee1c5d60fc2c6427c9a18776358f8510d051`.
