# A placement constraint for cap-four donor classes at 187 and 221

Consider a finite covering by moduli greater than one and coprime to 210, with at most four distinct classes per numerical modulus. The archived rolling comparison forces four bare classes at each of 11 and 13. It also forces four effective classes at both 187 and 221 when there are exactly two effective classes at 143. A squarefree class is effective when each of its first digits avoids the bare classes on that prime. The combined mass of all higher pure powers on a prime axis is smaller than a first-digit cylinder, so every effective class has positive mass after pure-power trimming. [Archived rolling comparison](../../2026-12-03/x20-look-at-obsidian-think-deeply/outputs/S4-saturated-rolling.md)

**Source-conditional result.** If there are exactly two effective classes at 143, the four effective classes at 187 and the four at 221 cannot all have the same residue modulo 17. The adjusted coverage upper is

$$
\frac{2782851927385064769594878507}{2784600000000000000000000000}<1.
$$

The comparison allows four effective classes at 2431, arbitrary higher prime powers, and arbitrary other primes. The old count-only upper for the same numerical inventory is above one. This is a conditional arithmetic consequence of the archived rolling certificate, with a native exact replay. A clean cross-family audit of the physical application is pending.

## Overlap after the earlier mixed classes

Write $\lambda_p$ for Haar probability on the $p$ coordinate, $S_p$ for that coordinate after removing all pure prime-power classes, and $\nu_p=\lambda_p(\cdot\mid S_p)$. The reference measure on the first three axes is $\nu_{11}\times\nu_{13}\times\nu_{17}$ because the frozen distortions at both 13 and 17 are zero. Write $H$ for the union of the mixed classes with greatest prime 13 on that product.

Fix a residue $t$ modulo 17. Among the effective classes at 187, let $a$ classes project to $t$, and among the effective classes at 221, let $b$ classes project to $t$. The first group specifies $a$ distinct residues modulo 11, and the second specifies $b$ distinct residues modulo 13. Each of the $a b$ pairs thus gives a disjoint first-digit box under $t$. Let $h$ count effective 143 cells in this grid. If $a,b>0$, a lower bound for the mass of the intersection outside $H$ is

$$
L(a,b,h)=\frac{3}{68}\frac{143}{63}
\left[
\left(\frac a{11}-\frac4{110}\right)
\left(\frac b{13}-\frac4{156}\right)
-\frac h{143}-\frac{23}{4290}
\right]_+.
$$

Set $L=0$ when either group is empty. Indeed, each first-digit strip avoids the bare classes, and its higher pure power deletions have mass at most $4/[p(p-1)]$. The selected 11–13 rectangle loses at most $h/143$ to squarefree rows. All deeper mixed 11–13 rows together have Haar mass at most

$$
4\sum_{i,j\ge1,\ (i,j)\ne(1,1)}11^{-i}13^{-j}
=\frac{23}{4290}.
$$

The normalization on 11 and 13 divides by at most $(7/11)(9/13)=63/143$. On 17 the normalized residue mass is at least its surviving Haar mass, $1/17-4/(17\cdot16)=3/68$. The same lower bound applies if several distinct moduli carry high exponents, because the geometric sum includes every depth. Distinct residues $t$ give disjoint boxes, so their lower bounds can be added. For $a=b=4$ and at most two effective 143 cells the resulting floor is $L(4,4,2)=313/42840$.

## Where the overlap enters the rolling comparison

The comparison here uses the unchanged archived schedule and depth-two lower baselines. Let $I$ be the union indicator for all stage-17 rows and $K$ the sum of their individual indicators. Let $O$ indicate the intersection of the selected 187 and 221 unions. At every point, $K-I\ge O$, since an overlap point belongs to at least two distinct stage-17 rows. Let $\Phi$ bound the subsequent prefix union at a fixed physical child and let $v_{17}$ be the archived deterministic lower bound on that continuation comparison. With $\beta_{17}=1-v_{17}$, the first step is

$$
I+(1-I)\Phi\le \Phi+\beta_{17}(K-O).
$$

Fix a physical history $x$ on 11 and 13. Integrate over $\nu_{17}$. As in the archived recurrence, compare the positive continuation over the 17 coordinate with its padded upper, holding $x$ fixed. The stage-17 linear term uses the padded row load. Denote this unchanged ordinary upper, before subtracting overlap, by $T(x)$. Thus the physical continuation after an earlier miss is at most $T(x)-\beta_{17}\mathbb E[O\mid x]$. The padding used in $T$ includes the same no-past comparison that gives the archived bound $T(x)\ge v_{13}$. If the 2431 inventory is reduced, its slots all use previously processed axes, so they occur in none of this baseline's no-past terms.

At stage 13, keeping the original baseline gives

$$
H+(1-H)\bigl(T(x)-\beta_{17}\mathbb E[O\mid x]\bigr)
\le T(x)+(1-v_{13})H-\beta_{17}(1-H)\mathbb E[O\mid x].
$$

Average this inequality. Use the archived upper for the first two terms, updated by its existing linear slot subtraction at 143 and 2431. The last term subtracts the actual overlap outside the earlier mixed 11–13 head. This argument leaves every conditional distortion and suffix estimate unchanged. It requires the mask $1-H$ for the displayed application of the original baseline inequality. The rational controls include counterexamples to simply dropping that mask in the abstract inequality.

## Exact experiment

From the depth-two, 16,000-prime-cutoff receipt, $\beta_{17}=4542134268109687578037/(5\cdot10^{21})$. Taking two missing 143 slots and keeping all four 2431 slots gives the old upper $130781226504295195534543/130000000000000000000000$. Subtracting $\beta_{17}\cdot313/42840$ gives the displayed strict upper, with margin $1748072614935230405121493/2784600000000000000000000000$.

The replay checks 1,024 exact rational instances of the masked two-stage inequality and a direct finite-grid calculation on the two lower axes. It enumerates 109 multisets of 17-digit count pairs with totals four and four. Since the two families have only eight classes, every profile uses at most eight digits. Bounding $h$ independently by $\min(2,ab)$ on each digit gives the following additional outcomes. The counts describe phase profiles for the one boundary inventory, and the remaining profiles still have unspecified positions on the other axes.

| Effective classes at 2431 | Excluded 17-digit group profiles |
| ---: | ---: |
| 0 | 9 |
| 1 | 5 |
| 2 | 3 |
| 3 | 1 |
| 4 | 1 |

## Receipt

- Command, exit 0

  ```powershell
  $archive = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply'
  python -B -I -X utf8 work/check-donor-phase-overlap.py "$archive/outputs/S4-saturated-rolling-Colab.json" "$archive/work/sol_analytic/s4-four-11/s4-k4-late-refined.json"
  ```

- [Native Windows Python 3.13.17 result](S4-saturated-phase-overlap-native.json), SHA-256 `3f511dcadc14b9aa9e033ecd252d8f36c4fc0741d5a617311b882ef5f9f6902a`
- [Exact rational checker](../work/check-donor-phase-overlap.py), SHA-256 `372b7615024f60c857b53e205f7f4db38a058ae1aaa45bf2dac67288df4f6673`
- [Pinned archived input](../../2026-12-03/x20-look-at-obsidian-think-deeply/outputs/S4-saturated-rolling-Colab.json), SHA-256 `7076fb9d495f20015a5090e268cda3a380b0001e1f39015e23b346f65ee7606b`
- [Pinned schedule](../../2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11/s4-k4-late-refined.json), SHA-256 `1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a`. The replay asserts both $\delta_{13}=0$ and $\delta_{17}=0$ from these exact bytes.
- [Lean algebra module](DonorPhaseMask.lean), SHA-256 `782dc0b8d41df4497328ea96200b12a6a48de293e6b06cdd5bcf6e3360de55c3`, checks the two algebraic inequalities and strict rational arithmetic. [Native Lean receipt](DonorPhaseMask-native-receipt.json), SHA-256 `50a745c675f61ebe2583470b117cecdb22651ca0d0029fc36ca9616beeded768`, records exit zero at trust zero and the standard three axioms for each declaration. The physical rolling comparison remains a source premise.
- [Independent Linux guest receipt](../work/research-judge/donor-phase-algebra/evidence/guest-receipt.json), SHA-256 `59c3336df1eaf41c8394597f91f12fe5e3e92ec6125b34bfa0ca502fbb9ed8cb`, with [challenge binding](../work/research-judge/donor-phase-algebra/evidence/guest-receipt.binding.json) SHA-256 `01815c572a1104182459a63102a79eaa6bce447957680f5e615a007978199e65`. All three algebra declarations passed the frozen challenge and independent kernel checks. The guest scope is the algebra module.

The eliminated placement would put eight classes on the same residue at 17. Enough of the resulting intersection survives the earlier classes to close this branch under the archived comparison. The cap-four donor and Erdős #7 both remain open.
