module

public import Flights.FD121T3.M3Aligned

/-!
# M3: the per-stage bound and the criterion `M3Criterion` for T1, T2 and T3

For a family satisfying the target hypotheses and a valid schedule, every stage `j` satisfies
`E_μ[charge_j] ≤ stageBound fam δ H p_j` as soon as `H ≥ max_k e_k`. The proof applies M2 to
the original labels (one per class mixed at `j`), then groups the aligned load by complete
cofactor, then integrates out the coordinates that the count does not read.
-/

@[expose] public section

namespace SchroederCovering

namespace M3

open Finset M1 MeasureTheory

variable (F : CongruenceFamily)

/- FORK: the T-family stage lemmas are removed. -/

lemma coordExp_le_lcm (j : Fin (numCoords F)) : coordExp F j ≤ lcmModuli F := by
  have hp := coordPrime_prime F j
  have h1 : coordExp F j < coordPrime F j ^ coordExp F j := Nat.lt_pow_self hp.one_lt
  have h2 : coordPrime F j ^ coordExp F j ∣ lcmModuli F := Nat.ordProj_dvd _ _
  have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero (lcm_ne_zero F j)) h2
  omega

end M3

end SchroederCovering
