import CRTPrimeGraphCycle

open scoped BigOperators

namespace CRTPrimeGraphOddCycle

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad CRTPrimeLoadCascade
  CRTS13InfiniteTail CRTS13UnconditionalClosure CRTMod6TailSharpening
  CRTPrimeGraphChromatic CRTPrimeGraphCore CRTPrimeGraphCycle

/-! ## Section 1: Prime-Sharing Walks and Closed Walks in `G(R)` -/

/-- An edge in the simple prime-sharing graph `G(R)`: distinct vertices sharing a prime factor. -/
def PrimeEdge (u v : ℕ) : Prop :=
  u ≠ v ∧ ¬ Nat.Coprime u v

theorem primeEdge_symm {u v : ℕ} (h : PrimeEdge u v) : PrimeEdge v u :=
  ⟨h.1.symm, fun hc => h.2 hc.symm⟩

/-- A walk in `G(R)` from `u` to `v`: a nonempty list `P` of vertices in `R` starting at `u`,
ending at `v`, with every consecutive pair forming a `PrimeEdge`. -/
def IsPrimeWalk (R : Finset ℕ) (u v : ℕ) (P : List ℕ) : Prop :=
  ∃ hpos : 0 < P.length,
    P[0]'hpos = u ∧ P[P.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = v ∧ (∀ x ∈ P, x ∈ R) ∧
      ∀ i : ℕ, (hi : i + 1 < P.length) → PrimeEdge (P[i]'(by omega)) (P[i + 1]'hi)

/-- A closed walk in `G(R)`: a nonempty list `w` of vertices in `R` where every consecutive pair
(wrapping around mod `w.length`) forms a `PrimeEdge`. -/
def IsPrimeClosedWalk (R : Finset ℕ) (w : List ℕ) : Prop :=
  ∃ hpos : 0 < w.length, (∀ x ∈ w, x ∈ R) ∧
    ∀ i : Fin w.length,
      PrimeEdge w[i.val]
        (w[(i.val + 1) % w.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))

/-- Trivial 0-edge walk `[u]` from `u` to `u`. -/
theorem isPrimeWalk_singleton {R : Finset ℕ} {u : ℕ} (hu : u ∈ R) :
    IsPrimeWalk R u u [u] := by
  refine ⟨by simp, rfl, rfl, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    rwa [hx]
  · intro i hi
    simp only [List.length_singleton] at hi
    omega

/-- Reversing a walk `u → v` gives a walk `v → u` of the same length. -/
theorem isPrimeWalk_reverse {R : Finset ℕ} {u v : ℕ} {P : List ℕ} (hP : IsPrimeWalk R u v P) :
    IsPrimeWalk R v u P.reverse := by
  rcases hP with ⟨hpos, h0, hlast, hmem, hedge⟩
  refine ⟨by simp [hpos], ?_, ?_, ?_, ?_⟩
  · simp only [List.getElem_reverse, Nat.sub_zero, hlast]
  · simp only [List.length_reverse, List.getElem_reverse]
    have hidx : P.length - 1 - (P.length - 1) = 0 := Nat.sub_self _
    simpa only [hidx] using h0
  · intro x hx
    exact hmem x (List.mem_reverse.mp hx)
  · intro i hi
    have hi' : i + 1 < P.length := by simpa only [List.length_reverse] using hi
    simp only [List.getElem_reverse]
    have h1 : P.length - 1 - (i + 1) + 1 = P.length - 1 - i := by omega
    have hlt : P.length - 1 - (i + 1) + 1 < P.length := by omega
    have he := primeEdge_symm (hedge (P.length - 1 - (i + 1)) hlt)
    simpa only [h1] using he

/-- Concatenating walks `P : u → v` and `Q : v → w` via `P ++ Q.tail` gives a walk `u → w`. -/
theorem isPrimeWalk_append_tail {R : Finset ℕ} {u v w : ℕ} {P Q : List ℕ}
    (hP : IsPrimeWalk R u v P) (hQ : IsPrimeWalk R v w Q) :
    IsPrimeWalk R u w (P ++ Q.tail) := by
  rcases hP with ⟨hPpos, hP0, hPlast, hPmem, hPedge⟩
  rcases hQ with ⟨hQpos, hQ0, hQlast, hQmem, hQedge⟩
  have hlen : (P ++ Q.tail).length = P.length + (Q.length - 1) := by
    simp [List.length_append, List.length_tail]
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rw [List.getElem_append_left hPpos]
    exact hP0
  · by_cases hQ1 : Q.length = 1
    · have htail_nil : Q.tail = [] := List.length_eq_zero_iff.mp (by simp [hQ1])
      have hvw : v = w := by
        rw [← hQ0, ← hQlast]
        have h0eq : Q.length - 1 = 0 := by omega
        simp only [h0eq]
      simp only [htail_nil, List.append_nil]
      rwa [← hvw]
    · have hge : P.length ≤ (P ++ Q.tail).length - 1 := by omega
      rw [List.getElem_append_right hge, List.getElem_tail]
      have hidx : (P ++ Q.tail).length - 1 - P.length + 1 = Q.length - 1 := by omega
      simpa only [hidx] using hQlast
  · intro x hx
    rcases List.mem_append.mp hx with hxP | hxQ
    · exact hPmem x hxP
    · exact hQmem x (List.mem_of_mem_tail hxQ)
  · intro i hi
    by_cases hlt : i + 1 < P.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact hPedge i hlt
    · by_cases heq : i + 1 = P.length
      · have hi_eq : i = P.length - 1 := by omega
        rw [List.getElem_append_left (by omega),
          List.getElem_append_right (by omega), List.getElem_tail]
        have hidx : i + 1 - P.length + 1 = 1 := by omega
        have h1 : P[i]'(by omega) = Q[0]'hQpos := by
          rw [hQ0, ← hPlast]; simp only [hi_eq]
        rw [h1]
        simpa only [hidx] using hQedge 0 (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
          List.getElem_tail, List.getElem_tail]
        have hidx1 : i + 1 - P.length + 1 = (i - P.length + 1) + 1 := by omega
        simpa only [hidx1] using hQedge (i - P.length + 1) (by omega)

/-- Combining walks `P : r → u`, `Q : r → v` of the same edge-count parity with an edge `u — v`
yields an odd-length closed walk `P ++ Q.reverse.dropLast`. -/
theorem exists_odd_closedWalk_of_same_parity_edge {R : Finset ℕ} {r u v : ℕ} {P Q : List ℕ}
    (hP : IsPrimeWalk R r u P) (hQ : IsPrimeWalk R r v Q)
    (hpar : (P.length - 1) % 2 = (Q.length - 1) % 2)
    (huv : PrimeEdge u v) :
    ∃ w : List ℕ, IsPrimeClosedWalk R w ∧ Odd w.length := by
  have hQr := isPrimeWalk_reverse hQ
  rcases hP with ⟨hPpos, hP0, hPlast, hPmem, hPedge⟩
  rcases hQr with ⟨hQrpos, hQr0, hQrlast, hQrmem, hQredge⟩
  let w : List ℕ := P ++ Q.reverse.dropLast
  have hQlen : Q.reverse.length = Q.length := List.length_reverse
  have hdl_len : Q.reverse.dropLast.length = Q.length - 1 := by
    simp
  have hwlen : w.length = P.length + (Q.length - 1) := by
    simp [w]
  have hwpos : 0 < w.length := by omega
  have hwodd : Odd w.length := by
    refine ⟨(P.length - 1 + (Q.length - 1)) / 2, ?_⟩
    omega
  refine ⟨w, ⟨hwpos, ?_, ?_⟩, hwodd⟩
  · intro x hx
    rcases List.mem_append.mp hx with hxP | hxQ
    · exact hPmem x hxP
    · exact hQrmem x (List.dropLast_subset _ hxQ)
  · intro i
    by_cases hlt : i.val + 1 < P.length
    · have hmod : (i.val + 1) % w.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, w]
      rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact hPedge i.val hlt
    · by_cases heq : i.val + 1 = P.length
      · have hi_eq : i.val = P.length - 1 := by omega
        by_cases hQ1 : Q.length = 1
        · have hmod : (i.val + 1) % w.length = 0 := by
            have hwl : w.length = P.length := by omega
            rw [heq, hwl, Nat.mod_self]
          simp only [hmod, w]
          rw [List.getElem_append_left (by omega), List.getElem_append_left hPpos]
          have hrv : r = v := by
            rw [← hQ.2.1, ← hQ.2.2.1]
            have h0eq : Q.length - 1 = 0 := by omega
            simp only [h0eq]
          have h1 : P[i.val]'(by omega) = u := by simp only [hi_eq, hPlast]
          rw [h1, hP0, hrv]
          exact huv
        · have hmod : (i.val + 1) % w.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod, w]
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            List.getElem_dropLast]
          have h1 : P[i.val]'(by omega) = u := by simp only [hi_eq, hPlast]
          have h2 : i.val + 1 - P.length = 0 := by omega
          rw [h1]
          simpa only [h2, hQr0] using huv
      · by_cases hlast : i.val + 1 < w.length
        · have hmod : (i.val + 1) % w.length = i.val + 1 := Nat.mod_eq_of_lt hlast
          simp only [hmod, w]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_dropLast, List.getElem_dropLast]
          have hidx : i.val + 1 - P.length = (i.val - P.length) + 1 := by omega
          simpa only [hidx] using hQredge (i.val - P.length) (by omega)
        · have hi_last : i.val + 1 = w.length := by omega
          have hmod : (i.val + 1) % w.length = 0 := by rw [hi_last, Nat.mod_self]
          simp only [hmod, w]
          rw [List.getElem_append_right (by omega), List.getElem_dropLast,
            List.getElem_append_left hPpos]
          have hidx1 : (i.val - P.length) + 1 = Q.reverse.length - 1 := by omega
          have h1 : P[0]'hPpos = Q.reverse[Q.reverse.length - 1]'(by omega) := by
            rw [hP0, hQrlast]
          rw [h1]
          simpa only [hidx1] using hQredge (i.val - P.length) (by omega)

/-! ## Section 2: Rotation, Splitting, and Minimal Odd Closed Walk → Simple Odd Cycle -/

/-- Rotating a closed walk preserves `IsPrimeClosedWalk`. -/
theorem isPrimeClosedWalk_rotate {R : Finset ℕ} {w : List ℕ}
    (hw : IsPrimeClosedWalk R w) (k : ℕ) :
    IsPrimeClosedWalk R (w.rotate k) := by
  rcases hw with ⟨hpos, hmem, hedge⟩
  have hlen : (w.rotate k).length = w.length := List.length_rotate w k
  refine ⟨by omega, ?_, ?_⟩
  · intro x hx
    exact hmem x ((List.mem_rotate).mp hx)
  · intro i
    have hi1 : (i.val + k) % w.length < w.length := Nat.mod_lt _ hpos
    have hget1 : (w.rotate k)[i.val] = w[(i.val + k) % w.length]'hi1 :=
      List.getElem_rotate w k i.val (by omega)
    have hget2 : (w.rotate k)[(i.val + 1) % (w.rotate k).length]'(Nat.mod_lt _ (by omega)) =
        w[((i.val + 1) % w.length + k) % w.length]'(Nat.mod_lt _ hpos) := by
      have h := List.getElem_rotate w k ((i.val + 1) % (w.rotate k).length) (Nat.mod_lt _ (by omega))
      simpa only [hlen] using h
    rw [hget1, hget2]
    have hmod_eq : ((i.val + 1) % w.length + k) % w.length =
        ((i.val + k) % w.length + 1) % w.length := by
      calc
        ((i.val + 1) % w.length + k) % w.length
            = (i.val + 1 + k) % w.length := by rw [Nat.mod_add_mod]
        _ = (i.val + k + 1) % w.length := by ring_nf
        _ = ((i.val + k) % w.length + 1) % w.length := by rw [Nat.mod_add_mod]
    simpa only [hmod_eq] using hedge ⟨(i.val + k) % w.length, hi1⟩

/-- If a closed walk `w` has `w[0] = w[k]` for `0 < k < w.length`, then both `w.take k` and
`w.drop k` are shorter closed walks in `G(R)`. -/
theorem isPrimeClosedWalk_split_of_eq_zero {R : Finset ℕ} {w : List ℕ}
    (hw : IsPrimeClosedWalk R w) {k : ℕ} (hk0 : 0 < k) (hklt : k < w.length)
    (heq : w[0]'(by omega) = w[k]'hklt) :
    IsPrimeClosedWalk R (w.take k) ∧ IsPrimeClosedWalk R (w.drop k) := by
  rcases hw with ⟨hpos, hmem, hedge⟩
  have h1len : (w.take k).length = k := List.length_take_of_le (by omega)
  have h2len : (w.drop k).length = w.length - k := List.length_drop
  constructor
  · refine ⟨by omega, fun x hx => hmem x (List.mem_of_mem_take hx), ?_⟩
    intro i
    by_cases hlt : i.val + 1 < k
    · have hmod : (i.val + 1) % (w.take k).length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, List.getElem_take]
      have hm2 : (i.val + 1) % w.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simpa only [hm2] using hedge ⟨i.val, by omega⟩
    · have hi_eq : i.val + 1 = k := by omega
      have hmod : (i.val + 1) % (w.take k).length = 0 := by
        have hlen_eq : i.val + 1 = (w.take k).length := by omega
        rw [hlen_eq, Nat.mod_self]
      simp only [hmod, List.getElem_take]
      rw [heq]
      have hm2 : (i.val + 1) % w.length = k := by
        rw [hi_eq]; exact Nat.mod_eq_of_lt hklt
      simpa only [hm2] using hedge ⟨i.val, by omega⟩
  · refine ⟨by omega, fun x hx => hmem x (List.mem_of_mem_drop hx), ?_⟩
    intro i
    by_cases hlt : i.val + 1 < w.length - k
    · have hmod : (i.val + 1) % (w.drop k).length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, List.getElem_drop]
      have hm2 : (k + i.val + 1) % w.length = k + (i.val + 1) := by
        have hassoc : k + i.val + 1 = k + (i.val + 1) := by omega
        rw [hassoc]; exact Nat.mod_eq_of_lt (by omega)
      simpa only [hm2] using hedge ⟨k + i.val, by omega⟩
    · have hi_eq : i.val + 1 = w.length - k := by omega
      have hmod : (i.val + 1) % (w.drop k).length = 0 := by
        have hlen_eq : i.val + 1 = (w.drop k).length := by omega
        rw [hlen_eq, Nat.mod_self]
      simp only [hmod, List.getElem_drop, Nat.add_zero]
      rw [← heq]
      have hm2 : (k + i.val + 1) % w.length = 0 := by
        have hsum : k + i.val + 1 = w.length := by omega
        rw [hsum, Nat.mod_self]
      simpa only [hm2] using hedge ⟨k + i.val, by omega⟩

/-- **Minimal Odd Closed Walk Is an Odd Simple Cycle (`exists_odd_simple_cycle_of_odd_closedWalk`)**:
if `G(R)` contains any odd closed walk, then `G(R)` contains an explicit `Nodup` odd simple cycle. -/
theorem exists_odd_simple_cycle_of_odd_closedWalk {R : Finset ℕ}
    (hex : ∃ w : List ℕ, IsPrimeClosedWalk R w ∧ Odd w.length) :
    ∃ cyc : List ℕ, IsPrimeCycle R cyc ∧ Odd cyc.length := by
  classical
  have hexn : ∃ n : ℕ, ∃ w : List ℕ, IsPrimeClosedWalk R w ∧ Odd w.length ∧ w.length = n := by
    obtain ⟨w, hw, hodd⟩ := hex
    exact ⟨w.length, w, hw, hodd, rfl⟩
  let m : ℕ := Nat.find hexn
  obtain ⟨w, hw, hodd, hwlen⟩ := Nat.find_spec hexn
  have hmin : ∀ w' : List ℕ, IsPrimeClosedWalk R w' → Odd w'.length → w.length ≤ w'.length := by
    intro w' hw' hodd'
    rw [hwlen]
    exact Nat.find_min' hexn ⟨w', hw', hodd', rfl⟩
  have hnodup : w.Nodup := by
    by_contra hdup
    rw [List.nodup_iff_injective_getElem] at hdup
    simp only [Function.Injective] at hdup
    push Not at hdup
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hdup
    have hij_ne : i ≠ j := fun h => hne (Fin.ext h)
    -- Without loss of generality `i < j`.
    wlog hij : i < j generalizing i j
    · exact this j hj i hi heq.symm hne.symm hij_ne.symm (by omega)
    let w' : List ℕ := w.rotate i
    have hw' : IsPrimeClosedWalk R w' := isPrimeClosedWalk_rotate hw i
    have hw'len : w'.length = w.length := List.length_rotate w i
    let k : ℕ := j - i
    have hk0 : 0 < k := by omega
    have hklt : k < w'.length := by omega
    have hw'eq : w'[0]'hw'.1 = w'[k]'hklt := by
      have h0 : w'[0]'hw'.1 = w[(0 + i) % w.length]'(Nat.mod_lt _ hw.1) :=
        List.getElem_rotate w i 0 hw'.1
      have hk : w'[k]'hklt = w[(k + i) % w.length]'(Nat.mod_lt _ hw.1) :=
        List.getElem_rotate w i k hklt
      rw [h0, hk]
      have hm1 : (0 + i) % w.length = i := by simp [Nat.mod_eq_of_lt hi]
      have hm2 : (k + i) % w.length = j := by
        have hsum : k + i = j := Nat.sub_add_cancel (Nat.le_of_lt hij)
        rw [hsum, Nat.mod_eq_of_lt hj]
      simpa only [hm1, hm2] using heq
    obtain ⟨hw1, hw2⟩ := isPrimeClosedWalk_split_of_eq_zero hw' hk0 hklt hw'eq
    have h1len : (w'.take k).length = k := List.length_take_of_le (by omega)
    have h2len : (w'.drop k).length = w.length - k := by rw [List.length_drop, hw'len]
    by_cases hk_odd : Odd k
    · have hle := hmin (w'.take k) hw1 (by rwa [h1len])
      omega
    · have h2_odd : Odd (w'.drop k).length := by
        rw [h2len]
        rcases hodd with ⟨t, ht⟩
        rw [Nat.not_odd_iff_even] at hk_odd
        rcases hk_odd with ⟨s, hs⟩
        exact ⟨t - s, by omega⟩
      have hle := hmin (w'.drop k) hw2 h2_odd
      omega
  have hge3 : 3 ≤ w.length := by
    have hne1 : w.length ≠ 1 := by
      intro h1
      have h0 := hw.2.2 ⟨0, by omega⟩
      have hm : (0 + 1) % w.length = 0 := by rw [h1]
      have hne_self := h0.1
      simp only [hm] at hne_self
      exact absurd rfl hne_self
    rcases hodd with ⟨t, ht⟩
    omega
  refine ⟨w, ⟨hge3, hnodup, hw.2.1, fun i => (hw.2.2 i).2⟩, hodd⟩

/-! ## Section 3: König's Theorem & Unconditional Erdős #7 Odd-Cycle Theorem -/

/-- **König's Odd-Cycle Theorem on `G(R)` (`exists_odd_simple_cycle_of_not_2colorable`)**:
if the prime-sharing graph `G(R)` has no proper `2`-coloring, then `G(R)` contains an explicit
odd-length simple cycle `cyc` (`IsPrimeCycle R cyc ∧ Odd cyc.length`). -/
theorem exists_odd_simple_cycle_of_not_2colorable {R : Finset ℕ}
    (hno : ¬ ∃ col : ℕ → Fin 2, IsProperPrimeColoring R 2 col) :
    ∃ cyc : List ℕ, IsPrimeCycle R cyc ∧ Odd cyc.length := by
  classical
  by_contra hno_odd
  have hno_walk : ¬ ∃ w : List ℕ, IsPrimeClosedWalk R w ∧ Odd w.length := fun hex =>
    hno_odd (exists_odd_simple_cycle_of_odd_closedWalk hex)
  let Connected (u v : ℕ) : Prop := ∃ P : List ℕ, IsPrimeWalk R u v P
  have hconn_refl : ∀ u ∈ R, Connected u u := fun u hu => ⟨[u], isPrimeWalk_singleton hu⟩
  have hconn_symm : ∀ {u v}, Connected u v → Connected v u := fun ⟨P, hP⟩ =>
    ⟨P.reverse, isPrimeWalk_reverse hP⟩
  have hconn_trans : ∀ {u v w}, Connected u v → Connected v w → Connected u w :=
    fun ⟨P, hP⟩ ⟨Q, hQ⟩ => ⟨P ++ Q.tail, isPrimeWalk_append_tail hP hQ⟩
  let comp (u : ℕ) : Finset ℕ := R.filter (fun x => Connected u x)
  have hcomp_ne : ∀ u ∈ R, (comp u).Nonempty := fun u hu =>
    ⟨u, Finset.mem_filter.mpr ⟨hu, hconn_refl u hu⟩⟩
  let rep (u : ℕ) : ℕ :=
    if h : (comp u).Nonempty then (comp u).min' h else 0
  have hrep_eq : ∀ {u v}, Connected u v → rep u = rep v := by
    intro u v huv
    have hcomp_eq : comp u = comp v := by
      ext x
      simp only [comp, Finset.mem_filter]
      exact ⟨fun ⟨hx, hux⟩ => ⟨hx, hconn_trans (hconn_symm huv) hux⟩,
        fun ⟨hx, hvx⟩ => ⟨hx, hconn_trans huv hvx⟩⟩
    simp only [rep, hcomp_eq]
  have hrep_conn : ∀ u ∈ R, Connected (rep u) u := by
    intro u hu
    have hne := hcomp_ne u hu
    have hmem : (comp u).min' hne ∈ comp u := Finset.min'_mem _ hne
    have hcu : Connected u ((comp u).min' hne) := (Finset.mem_filter.mp hmem).2
    simpa only [rep, hne, ↓reduceDIte] using hconn_symm hcu
  let ReachOdd (r u : ℕ) : Prop := ∃ P : List ℕ, IsPrimeWalk R r u P ∧ Odd (P.length - 1)
  let col : ℕ → Fin 2 := fun u =>
    if ReachOdd (rep u) u then ⟨1, by decide⟩ else ⟨0, by decide⟩
  apply hno
  refine ⟨col, ?_⟩
  intro u hu v hv hne hceq
  by_contra hnc
  have huv : PrimeEdge u v := ⟨hne, hnc⟩
  have hconn_uv : Connected u v := by
    refine ⟨[u, v], ⟨by simp, rfl, rfl, ?_, ?_⟩⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact huv
  have hreq : rep u = rep v := hrep_eq hconn_uv
  set r : ℕ := rep u with hr_def
  have hrv : rep v = r := hreq.symm
  by_cases hu_odd : ReachOdd r u
  · have hv_odd : ReachOdd r v := by
      by_contra hv_not
      simp only [col, ← hr_def, hrv, hu_odd, hv_not, ↓reduceIte] at hceq
      exact absurd (congrArg Fin.val hceq) (by decide)
    obtain ⟨P, hP, hPodd⟩ := hu_odd
    obtain ⟨Q, hQ, hQodd⟩ := hv_odd
    have hpar : (P.length - 1) % 2 = (Q.length - 1) % 2 := by
      rcases hPodd with ⟨a, ha⟩
      rcases hQodd with ⟨b, hb⟩
      omega
    exact hno_walk (exists_odd_closedWalk_of_same_parity_edge hP hQ hpar huv)
  · have hv_not : ¬ ReachOdd r v := by
      intro hv_odd
      simp only [col, ← hr_def, hrv, hu_odd, hv_odd, ↓reduceIte] at hceq
      exact absurd (congrArg Fin.val hceq) (by decide)
    obtain ⟨P, hP⟩ := hrep_conn u hu
    obtain ⟨Q, hQ⟩ := hrep_conn v hv
    rw [hrv] at hQ
    have hPeven : Even (P.length - 1) :=
      Nat.not_odd_iff_even.mp (fun ho => hu_odd ⟨P, hP, ho⟩)
    have hQeven : Even (Q.length - 1) :=
      Nat.not_odd_iff_even.mp (fun ho => hv_not ⟨Q, hQ, ho⟩)
    have hpar : (P.length - 1) % 2 = (Q.length - 1) % 2 := by
      rcases hPeven with ⟨a, ha⟩
      rcases hQeven with ⟨b, hb⟩
      omega
    exact hno_walk (exists_odd_closedWalk_of_same_parity_edge hP hQ hpar huv)

/-- **Unconditional Erdős #7 Odd-Cycle Theorem (`forbid_5_7_exists_odd_prime_sharing_cycle`)**:
if no repeating mixed label `d ∈ R` is divisible by `5` or `7`, then `R` MUST contain an explicit
**odd-length simple cycle** `cyc` (`IsPrimeCycle R cyc ∧ Odd cyc.length`, length `≥ 3`, odd!) of
distinct repeating mixed labels in `R` (ZERO `60k` table, ZERO `hU`, ZERO `|R|` bound!). -/
theorem forbid_5_7_exists_odd_prime_sharing_cycle (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (h5 : ∀ d ∈ R, ¬(5 ∣ d)) (h7 : ∀ d ∈ R, ¬(7 ∣ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ cyc : List ℕ, IsPrimeCycle R cyc ∧ Odd cyc.length :=
  exists_odd_simple_cycle_of_not_2colorable
    (forbid_5_7_no_2coloring R A c p₁ p₂ hA0 hA1 hpair hc h5 h7 hdef)

#print axioms primeEdge_symm
#print axioms isPrimeWalk_singleton
#print axioms isPrimeWalk_reverse
#print axioms isPrimeWalk_append_tail
#print axioms exists_odd_closedWalk_of_same_parity_edge
#print axioms isPrimeClosedWalk_rotate
#print axioms isPrimeClosedWalk_split_of_eq_zero
#print axioms exists_odd_simple_cycle_of_odd_closedWalk
#print axioms exists_odd_simple_cycle_of_not_2colorable
#print axioms forbid_5_7_exists_odd_prime_sharing_cycle

end CRTPrimeGraphOddCycle
