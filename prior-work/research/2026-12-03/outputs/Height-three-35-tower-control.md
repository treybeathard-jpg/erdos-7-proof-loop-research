# A height-three control for the 35-cofactor allowance

The single configuration tested under Foundry candidate `d41dbe2e` contributes $13/490$ of extra phase mass, exceeding the saved allowance $1-B$. It rules out a uniform bound by that allowance over the tested class of partial heads.

| Modulus | Original residue | Ternary condition | Exterior residue mod 35 |
| ---: | ---: | --- | ---: |
| 3 | 0 | $0\bmod 3$ | |
| 9 | 1 | $1\bmod 9$ | |
| 27 | 4 | $4\bmod 27$ | |
| 35 | 0 | All leaves | 0 |
| 105 | 71 | $2\bmod 3$ | 1 |
| 315 | 212 | $5\bmod 9$ | 2 |
| 945 | 248 | $5\bmod 27$ | 3 |

The least common multiple is $945=27\cdot35$. The three pure ternary rows leave 14 live leaves modulo 27. The partial head has no pure rows at 5 or 7, and both distortion thresholds are zero, so the exterior law on each live leaf is uniform modulo 35. Each leaf has phase 0. After retaining any one active phase, the remaining mass on that leaf is the number of additional distinct phases divided by 35. Phase 1 is active on nine live leaves, phase 2 on three, and phase 3 on one. Uniformly averaging over the live leaves gives

$$
\frac{9+3+1}{14\cdot35}=\frac{13}{490}
> 1-B = \frac{3013330494289750279503}{250000000000000000000000}.
$$

The strict margin is $177346805779802236304353/12250000000000000000000000$. This control leaves holes. A comparison restricted to configurations that also incur the other charges in $B$ still needs a joint argument. The unrestricted question of whether an odd distinct cover forces two different mixed cofactors to repeat remains open.

## Replay

Run from this workspace. The checker examines the 945 residues of the single selected table and prints every live leaf’s active phases. [Standalone Python checker](check_height_three_35_tower_control.py)

```powershell
python -B -I -X utf8 outputs/check_height_three_35_tower_control.py
```

Exit code `0`. Checker SHA-256 `3aafb07bf6978344579e737df0e6c7a010c1adcf2edda2b53e5b9d811e252b8a`.
