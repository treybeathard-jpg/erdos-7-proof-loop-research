module

public import Flights.FD121T3.M5Run
public import Flights.FD121T3.CappedProposals

/-!
# Q024 stage Q1: capped M5 checker interface (PROPOSAL ONLY, review pending, nothing proved)

The accepted checker (`M5Check.lean`) hard-codes the free constants at every prime `n` of a run:
`C = (n-1)/(n-2-T)`, `δ_n = T/(n-2)`, `d_n = n - 2`, the free mean factor `1 + C/(n-1)` and the
free third-moment factor `1 + C(7n²-2n+1)/(n-1)³`. It is not changed. This file adds a parallel
**cap-1** checker for profiles with `h p = 1` for every `p ≥ 5` (`CapOneFromFive`):

* threshold `T` at prime `n` means `δ_n = T/(n-1)`, `d_n = n - 1`, `C_n = n/(n-1-T)`;
* side condition `T + 2 ≤ n` (so `δ_n < 1` and `C_n ≤ n`) and `T ≤ Nmax`;
* genuine cap-1 atoms: `P(min(K,1) = 1) = C_n/n = 1/(n-1-T)`, via the accepted
  `heights n n (n-1-T) 1` (exact mode) or `V.step a0 a1 0` (vector mode);
* complete moment factors `1 + C/n = 1 + 1/(n-1-T)` and `1 + 7C/n = 1 + 7/(n-1-T)`, rounded up;
* the stage charge uses the accepted `chargeOf` with denominator `d_n - T = n - 1 - T`.

The checker functions below are computable definitions (same recursor style as the accepted
checker, so that ordinary kernel reduction can evaluate them). They carry no claim. The only
claim is the `def … : Prop` `CappedM5CloseOfRun`, which is unproved.

STATUS: NOT elaborated by Lean in this session (no toolchain was available for the uploaded
project). Fix syntax/elaboration errors only, without changing the mathematical content.
-/

@[expose] public section

namespace SchroederCovering

namespace Capped

open M5

/-! ## Cap-1 checker (computable definitions; no claim) -/

/-- Cap-1 side conditions at prime `n`, threshold `T`: `T + 2 ≤ n` and `T ≤ Nmax`. -/
def okPrimeC (n T : ℕ) : Bool :=
  Nat.ble (T + 2) n && Nat.ble T Nmax

/-- Mean update `M1 · (1 + 1/Cd)` (`Cd = n - 1 - T`, i.e. `1 + C/n`), rounded up. -/
def m1StepC (M1 Cd : ℕ) : ℕ := cdiv (M1 * (Cd + 1)) Cd

/-- Third-moment update `M3 · (1 + 7/Cd)` (i.e. `1 + 7C/n`), rounded up. -/
def m3StepC (M3 Cd : ℕ) : ℕ := cdiv (M3 * (Cd + 7)) Cd

/-- One exact-mode cap-1 prime stage. -/
def primeEC (n T : ℕ) (st : St) : Option St :=
  cond (okPrimeC n T)
    (Option.rec (motive := fun _ => Option St) none
      (fun ch => some ⟨expand st.ν (heights n n (n - 1 - T) 1),
        m1StepC st.M1 (n - 1 - T), m3StepC st.M3 (n - 1 - T), st.acc + ch⟩)
      (chargeOf st.M1 (S * Lval st.ν T 1) T (n - 1 - T)))
    none

/-- Exact-mode cap-1 loop over `k` odd numbers starting at `n`. -/
def runEC (F T : ℕ) (k : ℕ) : ℕ → St → Option St :=
  Nat.rec (motive := fun _ => ℕ → St → Option St) (fun _ st => some st)
    (fun _ ih n st =>
      cond (isPrimeK F n)
        (Option.rec (motive := fun _ => Option St) none (fun st' => ih (n + 2) st')
          (primeEC n T st))
        (ih (n + 2) st)) k

/-- One vector-mode cap-1 prime stage: multiplier step with atoms
`a0 = ⌈S (n-2-T)/(n-1-T)⌉`, `a1 = ⌈S/(n-1-T)⌉`, `a2 = 0`. -/
def primeVC (n T : ℕ) (L : V) (s : VS) : Option VS :=
  cond (okPrimeC n T)
    (Option.rec (motive := fun _ => Option VS) none
      (fun ch => some ⟨V.step (cdiv (S * (n - 2 - T)) (n - 1 - T)) (cdiv S (n - 1 - T)) 0 s.v,
        m1StepC s.M1 (n - 1 - T), m3StepC s.M3 (n - 1 - T), s.acc + ch⟩)
      (chargeOf s.M1 (V.dot s.v L) T (n - 1 - T)))
    none

/-- Vector-mode cap-1 loop over `k` odd numbers starting at `n`. -/
def runVC (F T : ℕ) (L : V) (k : ℕ) : ℕ → VS → Option VS :=
  Nat.rec (motive := fun _ => ℕ → VS → Option VS) (fun _ s => some s)
    (fun _ ih n s =>
      cond (isPrimeK F n)
        (Option.rec (motive := fun _ => Option VS) none (fun s' => ih (n + 2) s')
          (primeVC n T L s))
        (ih (n + 2) s)) k

/-- Run one block with the cap-1 checker: `c = 0` vector mode, `c = 1` exact mode
(`c > 1` is rejected). -/
def runBlockC (F : ℕ) (b : Blk) (st : St) : Option St :=
  cond (Nat.beq (b.start % 2) 1 && Nat.beq (b.stop % 2) 1 && Nat.ble b.start b.stop &&
      Nat.ble b.c 1)
    (cond (Nat.beq b.c 0)
      (Option.rec (motive := fun _ => Option St) none
        (fun s => some ⟨materializeV st.ν s.v, s.M1, s.M3, s.acc⟩)
        (runVC F b.T (Lvec st.ν b.T) ((b.stop - b.start) / 2) b.start
          ⟨V.unit, st.M1, st.M3, st.acc⟩))
      (runEC F b.T ((b.stop - b.start) / 2) b.start st))
    none

/-- Run contiguous blocks with the cap-1 checker starting at `n`. -/
def runBlocksC (F : ℕ) (bs : List Blk) : ℕ → St → Option (ℕ × St) :=
  List.rec (motive := fun _ => ℕ → St → Option (ℕ × St)) (fun n st => some (n, st))
    (fun b _ ih n st =>
      cond (Nat.beq b.start n)
        (Option.rec (motive := fun _ => Option (ℕ × St)) none (fun st' => ih b.stop st')
          (runBlockC F b st))
        none) bs

/-- FORK (tau_3). Seed state at stage `5` (`δ₃ = 0`, `C₃ = 3`, cap `1` at `3`, the modulus `3` used twice):
`P(K₃ ≥ 1) = min(1, C₃/3) = 1`, so `D₅ = 1 + min(K₃,1) = 2` with probability `1`; mean `2`, third moment `8`,
accumulated charge `0` (the stage-3 charge is zero). Data only; no claim. -/
def seedP5 : St := ⟨expand [(1, S)] (heights 3 3 1 1), 2 * S, 8 * S, 0⟩

/-! ## Capped invariant (definition) -/

/-- Capped invariant at a block boundary `n` (same four components as the accepted `Inv`, for
the capped count, capped heights and capped stage bounds). -/
def InvC (h : ℕ → ℕ) (δ : ℕ → ℝ) (H n : ℕ) (st : St) : Prop :=
  (∀ f, M5.Dec f → capHeightExpect h δ H n (fun K => f (capCount h n K)) ≤ M5.ev f st.ν / S) ∧
  capHeightExpect h δ H n (fun K => (capCount h n K : ℝ) ^ 1) ≤ st.M1 / S ∧
  capHeightExpect h δ H n (fun K => (capCount h n K : ℝ) ^ 3) ≤ st.M3 / S ∧
  ∑ q ∈ capStagePrimes h (n - 1), capStageBound h δ H q ≤ st.acc / S

/-! ## Primary capped checker interface (proposed, unproved) -/

/-- **PROPOSED (unproved) capped checker-to-M5 interface.** For every profile with cap `1` from
`5` on, block list, seed `st0`, final state `stF`, cut-off `B` and real `ℓ`: if the capped seed
invariant holds at `5` for every valid schedule with `δ₃ = 0` and every `H ≥ Hnum`, the cap-1
checker run from `5` ends exactly at `B + 1` in state `stF`, `286 ≤ B`, `B + 1 ≤ Bnd`,
`5 ≤ ℓ < log B`, and `stF.acc / S + (stF.M3 / S) · tailMultiplier B ℓ 0 < 1`, then
`CappedM5Close h`.

The intended schedule witness (not in the statement, since `CappedM5Close` is existential) is
`δ p = 1/2` for `p > B`, `δ p = T/(p-1)` at a prime `p ≤ B` of a block with threshold `T` and
`T + 2 ≤ p`, and `0` otherwise. Unlike the accepted interface there is no `δ₅ = 0` premise:
the Q024 seed involves only the prime `3`. The concrete run equality and the strict final
inequality remain obligations of the data stage. -/
def CappedM5CloseOfRun : Prop :=
  ∀ (h : ℕ → ℕ) (bl : List Blk) (st0 stF : St) (B : ℕ) (ℓ : ℝ),
    CapOneFromFive h →
    (∀ δ H, ValidSchedule δ → δ 3 = 0 → Hnum ≤ H → InvC h δ H 5 st0) →
    runBlocksC F1010 bl 5 st0 = some (B + 1, stF) →
    286 ≤ B → B + 1 ≤ Bnd →
    5 ≤ ℓ → ℓ < Real.log B →
    (stF.acc : ℝ) / S + (stF.M3 : ℝ) / S * tailMultiplier B ℓ 0 < 1 →
    CappedM5Close h

end Capped

end SchroederCovering
