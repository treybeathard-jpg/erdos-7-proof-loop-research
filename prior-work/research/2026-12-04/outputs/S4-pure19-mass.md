# Actual bare classes at 19 in a cap-four donor

The unchanged rolling schedule gives two further necessary conditions for a finite cap-four donor with all numerical moduli greater than one and coprime to 210.

- Every donor must contain a bare class modulo 19.
- A donor with exactly three bare classes modulo 17 must contain all four distinct bare classes modulo 19 allowed by the multiplicity cap. This applies to both remaining effective 221 counts.

These are constraints on physical classes. The published period condition allows the factor 19 to occur in a composite modulus. All mixed moduli and arbitrary higher prime powers remain in scope.

At prime $p$, $k$ bare classes imply a pure-power Haar union upper $u_p=k/p+4/[p(p-1)]$. Replaying with $D_p=(p-1)(1-u_p)$ adjusts the mixed load, the nested cylinder factors and the full first and third moments. At 19 the threshold remains $2/7$. The clipped comparison at 19 uses the same physical denominator in both branches. All baselines depending on this factor are recomputed.

| Bare-17 cap | Bare-19 cap | Full-inventory directed upper |
| ---: | ---: | ---: |
| 4 | 0 | $9554036963063812623321/10000000000000000000000$ |
| 3 | 2 | $9637797986695514334819/10000000000000000000000$ |
| 3 | 3 | $4921022088321246061171/5000000000000000000000$ |

The last test was reserved with one missing 221 slot. Its unreduced upper is already strict, so the conclusion uses all four mixed 221 slots. The receipt also records the separately adjusted upper in the smaller inventory.

Native command, exit 0.

```powershell
$archived = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11'
python -B -I -X utf8 work/check-donor-pure19-mass.py "$archived/check_s4_saturated_rolling.py" "$archived/s4-k4-late-refined.json"
```

- [Exact native result](S4-pure19-mass-native.jsonl), SHA-256 `2b995779c2b8dafe02a86184cba1d0c9c770d1a3287fefb02ffde0027c4fe862`
- [Replay driver](../work/check-donor-pure19-mass.py), SHA-256 `98924c79a75eb8ef1ebad7babe972ac71777d4629afc11a6ae9d7a23e64a50fb`
- [Frozen rolling core](../../2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11/check_s4_saturated_rolling.py), SHA-256 `7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27`
- [Frozen schedule](../../2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11/s4-k4-late-refined.json), SHA-256 `1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a`

This is source-conditional exact arithmetic. Full kernel verification and a cross-family replay remain pending. The donor and Erdős #7 remain open.
