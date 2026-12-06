# Square phases in a cap-four donor

A cap-four donor here is a finite covering of the integers by congruence classes with moduli greater than one, all coprime to 210, with at most four distinct classes per numerical modulus. The square-phase tests ask how the actual classes at $p^2$ can be distributed among first digits modulo $p$ that avoid all classes of exact modulus $p$. The partition $3+1$, for example, puts three distinct square classes over one live digit and a fourth over another. A balanced digit profile has at most one square class above each live digit.

**Evidence grade.** AGY's archived Python certificates give exact rational upper bounds for a specified rolling comparison. A covering would require that comparison to reach one, subject to the physical reference-law, monotonicity, and extraction arguments. The 32k and 64k calculations use saturated bare counts at 11, 13 and 17. Applying them to every cap-four donor uses the earlier arguments forcing four bare classes at these primes. The two archived 64k runs used the same checker bytes. Donor existence and unrestricted Erdős 7 remain open.

## Rolling cutoff at 32,000

The hypothesis is that no live digit at any prime in the tested window carries three effective square classes. At 11, 13, 17 and 19 the possible padded partitions then are $1+1+1+1$, $2+1+1$ and $2+2$. The checker enumerates 27 triples at 11, 13 and 17. An upper bound covering all three possibilities at 19 accounts for all 81 profiles. It also checks the corresponding bound for each later prime in the window. The cutoff is the **value** of the last allowed prime in the rolling prefix, with the calculation continued separately through 300,000 and then by an analytic tail bound.

| Last prime in the tested square window | Largest directed upper, approximately | Profiles below one |
| --- | ---: | ---: |
| 23 | 0.999913867091 | 81/81 |
| 29 | 0.999548609254 | 81/81 |
| 31 | 0.999258189314 | 81/81 |

The smallest window gives the strongest placement conclusion. Under the comparison premises, some prime in {11, 13, 17, 19, 23} must have three distinct effective square classes above the same live first digit. The archived result records the exact worst fraction, the maximizing triple, and the number of monotonicity checks for each window. [32k receipt](reference/32k-original.json)

## Rolling cutoff at 64,000

The three rows below are the exact input tests recorded in the 64k receipt. “Ordinary” uses the saturated ordinary upper for an axis and allows arbitrary square-class placement there. The driver denotes this worst-case cap by `(4,)` on some axes. In T2 the $3+1$ partition specifies the 13-axis calculation. All three tests maximize over the effective occupancy branches at 187 and 221 and check four monotonicity inequalities.

| Test | Restrictions supplied to the comparison | Largest directed upper, approximately |
| --- | --- | ---: |
| T1 | Ordinary at 11. Balanced at 13, 17, 19, 23, 29 and 31. | 0.999526433238 |
| T2 | Balanced at 11. Partition $3+1$ at 13. Ordinary from 17 onward. | 0.999685833139 |
| T3 | Balanced at 11, 23 and 29. Ordinary at 13, 17 and 19. | 0.999960909255 |

In particular T3 requires a square-class pair above a live first digit for some prime in {11, 23, 29}, conditional on the comparison. T1 makes the same assertion for {13, 17, 19, 23, 29, 31}. The exact fractions and the four branch estimates are in the [original receipt](reference/64k-original.json) and the [second run's receipt](reference/64k-second-run.json).

**Two distinct primes must have square-class pairs.** A single prime satisfying both T1 and T3 would have to be 23 or 29. The earlier root-balance computation also requires a pair at one of 11, 13 and 17. Assuming every one of these three primes is balanced gives an upper bound of 1996599437347420022183/2000000000000000000000, below one. Hence at least two distinct primes in {11, 13, 17, 19, 23, 29, 31} have pairs, under the same physical comparison premises. The exact fractions, the archived execution status and 144 finite verification cases are included. [16k comparison](reference/16k-root-balance.json) · [Exit record](reference/16k-run.log) · [Finite geometry checks](reference/16k-finite-geometry.json)

## Reproduce the results

Use a standard CPython 3.11 or later interpreter and run from this directory. The commands need only the Python standard library. The original development paths are preserved in the archived files for provenance. The entry point preloads the packaged helper and supplies the four local input paths to each original driver. Each full run stages a byte-for-byte copy of its driver in a temporary directory.

```powershell
python -B -I -X utf8 replay.py
python -u -B -I -X utf8 replay.py --run 32k --save my-run
python -u -B -I -X utf8 replay.py --run 64k --save my-run
```

The first command verifies the input hashes, exact signs, profile counts, equality of independently executed 64k outputs, and several local prime-coordinate calculations. Each full command recomputes the comparison and compares every result field, including the exact fractions, to the archive. A full run retains its new JSON when `--save` is supplied. Choose a fresh destination for each repeat of the same cutoff. The original runs recorded 329 seconds for 32k and 1,461 seconds for 64k. A second 64k run took 1,467 seconds.

To regenerate the 16k calculation, run these commands from the same directory. The first prints the finite geometry result. The second writes a fresh raw numerical receipt to the working directory. Compare its `results` field with `reference/16k-root-balance.json`.

```powershell
python -B -I -X utf8 sources/check-root-balance-physical.py reference/16k-root-balance.json
python -u -B -I -X utf8 sources/hosted-root-balance.py --core sources/check_s4_saturated_rolling.py --schedule sources/s4-k4-late-refined.json --helpers sources/check-donor-221-branch-native.py --output 16k-replay.json
```

## Sources and proof dependencies

- [32k driver](sources/certify_32k_no3cluster_theorem.py) and [its parameter and extraction functions](sources/certify_16k_no3cluster_theorem.py)
- [64k driver](sources/certify_64k_sniper_3targets.py) and [its parameter and extraction functions](sources/certify_16k_two_cluster_primes.py)
- [Rolling comparison](sources/check_s4_saturated_rolling.py), [complete prime schedule](sources/s4-k4-late-refined.json), [continuation-table capture](sources/check-donor-221-branch-native.py), and [modified stage and positive-part functions](sources/hosted-root-balance.py)
- [Physical reference law for live prime digits](proof/reference-law.md) and [two-anchor continuation argument](proof/two-anchor-continuation.md)

The fixed schedule specifies 6,052 prime entries and the default 1/2. Reading its `stages` and `default` fields suffices to regenerate all the thresholds. The rolling stage uses prime-coordinate caps under the chosen law, a finite suffix estimate to 300,000 and a cubic bound beyond that. The square partitions modify the first-depth mass and the geometric tail of deeper classes. The two-anchor bounds use occupancy at 187 and 221. A kernel proof connecting every physical donor to these numerical cases remains open. The [manifest](sha256.json) records the hashes of all 17 archived inputs, sources, proof notes and receipts. The [packet validation](validation.json) records commands, exit codes, checker hashes and output hashes for the native integrity and finite geometry checks.
