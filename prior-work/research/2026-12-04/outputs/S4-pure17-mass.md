# Pure 17-power coverage in a cap-four donor

A finite covering by moduli greater than one and coprime to 210, with at most four distinct classes per numerical modulus, must contain at least three distinct classes modulo 17 under the archived rolling comparison. This constrains the actual modulus 17. The older period conditions allow the prime 17 to enter through a composite modulus. The present calculation allows every higher exponent and every other prime.

## Physical input and exact bounds

Write $u$ for an upper bound on the Haar mass of the union of all pure 17-power classes. With at most $k$ bare classes modulo 17, the upper $u=(k+1/4)/17$ follows by summing all higher pure powers with four classes per depth. On the normalized surviving 17-coordinate, a depth-$e$ cylinder has mass at most $17^{-e}/(1-u)$. Thus $D_{17}=16(1-u)$ replaces 12 in the archived stage-17 load $4(N-1)/D_{17}$, in the subsequent geometric factors, and in the full first and cubic moments. The linear 17 threshold stays zero. All other physical inputs and thresholds stay fixed. The directed lower baseline at 13 is recomputed with the new 17 factor.

| Pure 17 union upper | Interpretation | Directed coverage upper |
| ---: | --- | ---: |
| $1/4$ | Saturated control | $2586034510858107796779/2500000000000000000000$ |
| $9/68$ | At most two bare classes | $2462387947646944598843/2500000000000000000000$ |
| $3/17$ | At most three bare and no effective higher powers | $313076932119738040163/312500000000000000000$ |
| $3/16$ | Prescribed physical pure-union cap | $10063555457684049790439/10000000000000000000000$ |
| $13/68$ | At most three bare classes | $2519714990590309611491/2500000000000000000000$ |

Only the at-most-two case has a total below one without additional phase or inventory information. Its upper is about 0.9849551791. In particular a donor's pure 17 union exceeds $9/68$, and it must have at least three bare classes at 17.

## Replay

The native Windows replay ran the same depth-two lower and unrestricted upper through 16,000, independently recomputing the finite scalar suffix through 300,000 and its analytic infinite tail for each input. It reproduced the archived saturated upper and the 17 baseline exactly before running the four physical cases. It also ran the archived tiny two-branch regression under each replacement.

- [Native exact receipt](S4-pure17-mass-native.jsonl), SHA-256 `23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794`
- [Replay driver](../work/check-donor-pure17-mass.py), SHA-256 `1e23efdb952fd24aad19f8eb48ce85e48f5cf7e1effaade6df630dd2596144a4`
- [Frozen rolling core](../../2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11/check_s4_saturated_rolling.py), SHA-256 `7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27`
- [Frozen schedule](../../2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11/s4-k4-late-refined.json), SHA-256 `1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a`

Command from the campaign workspace, exit 0.

```powershell
$archived = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11'
python -B -I -X utf8 work/check-donor-pure17-mass.py "$archived/check_s4_saturated_rolling.py" "$archived/s4-k4-late-refined.json"
```

This is source-conditional, computer-assisted arithmetic. A cross-family replay and full kernel verification are pending. The donor and Erdős #7 remain open.
