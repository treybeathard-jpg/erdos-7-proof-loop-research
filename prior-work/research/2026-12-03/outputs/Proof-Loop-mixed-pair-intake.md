# Proof Loop evidence intake for the mixed-cofactor pair

Two completed Codex results are being submitted to Thin Proof Loop as retrospective external evidence. The evidence predates this intake. The two unrestricted replays use different implementations from the same vendor family. The bounded window has one implementation. Proposed bank grade is **MEASURED** for the exact checks, pending authorized statement-bank review. The Foundry queue records them as **CANDIDATE**, with premise use disabled.

## E7-20261203-MIXED

Every hypothetical finite distinct odd cover has two actual moduli $3^i d,3^j d$ with $i\ne j$, $3\nmid d$, at least two different primes dividing $d$, and different residues modulo $d$ on a common ternary fibre outside every pure power of 3. The cover's exponents and prime count are unrestricted. The recorded exact comparison is $9882744425622004960937/10^{22}$. The independent implementation gives $246986669505710249720497/250000000000000000000000$. These results exclude singleton mixed projections on every surviving fibre as a covering mechanism.

- Command `python -B -I -X utf8 check_odd_mixed_cofactor_repeat.py`, rc=0.
- Command `python -B -I -X utf8 check_odd_mixed_cofactor_repeat_capped.py`, rc=0.

## E7-20261203-PAIR-LOCALIZATION

A pair of the same type exists with both ternary exponents at most 8 and $P^+(d)\le600000$, with every prime exponent of $d$ at most 5. The rest of the covering is unrestricted. The recorded strict upper is 9993563898451981006943/10^22 (approximately 0.9993563898451981) from one exact implementation. This establishes a finite inventory of admissible pairs. A tighter threshold is a separate question under the same coordination record.

- Command `python -B -I -X utf8 check_odd_mixed_cofactor_repeat.py --bounded-pair`, rc=0.
- The unrestricted capped-factor checker does not attest to the finite-window bound.

## Source identities

Paths below are relative to this card. Run checkers from the same directory.

| Source | SHA-256 |
|---|---|
| [Written argument and results](Odd-cover-forces-a-mixed-cofactor-repeat.md) | `8d68621cf0a6a6dc51c7412212cf9ffafe215477a45d8476a4711863be9cdfd1` |
| [Primary exact checker](check_odd_mixed_cofactor_repeat.py) | `c4a114cf7c8a9131359b1ed661bed39bd3d5da25cf5551f2ce8480d465e6aa20` |
| [Unrestricted capped-factor checker](check_odd_mixed_cofactor_repeat_capped.py) | `6567088a0a2577f689ab573bb1987feb62da3f467a9bb48cc25cd81c5fe5a3de` |
| [Shared input and helper](check_odd_bare_prime_multiplicity.py) | `8c9fb0dd8a5fc785f84c3206178f9f7555bb5cdb08c18a55f4c6e16b41f21836` |

Logical scope and the two localizations are compared in [the written argument](Odd-cover-forces-a-mixed-cofactor-repeat.md). The shared status IDs are registered at `Brain/Erdos-7/2026-12-01-prior-work-and-breakthroughs.md`. The official Claude Code-owned statement bank is a separate review and filing step. The pending intake CLI returned `filed CANDIDATE dc3143df` and `filed CANDIDATE 3741b061`, and both entries were read back from `Foundry/Erdos7/Candidates/Unfinished findings.md`.
