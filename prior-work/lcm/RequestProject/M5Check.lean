module

public import Mathlib

/-!
# M5: computable sparse integer certificate checker (internal helper definitions)

Pure `Nat` functions written directly with the recursors `Nat.rec`, `List.rec`, `Bool.rec`
(through `cond`) and the kernel-accelerated `Nat` primitives, so that ordinary kernel reduction
(`decide +kernel`) evaluates them efficiently. No `native_decide`, no compiler trust. Their
mathematical meaning is established in `M5Sound*.lean`. Nothing here is a primary statement.

* A *measure* `Meas` is a list of `(state, weight)` pairs; weights are numerators over `S`.
* `ν` is a stored (upper-rounded, downward-moved) law of the cofactor count `N`; it is used
  only for decreasing test functions.
* Inside a *vector block* the multiplier `∏ (1 + min(K_p, 2))` (capped at `16`) is stored on
  the nine states `1, 2, 3, 4, 6, 8, 9, 12, 16` (structure `V`).
-/

@[expose] public section

namespace SchroederCovering

namespace M5

/-- Common denominator of all stored numerators. -/
def S : ℕ := 10 ^ 40

/-- Storage limit: every threshold `T` used satisfies `T ≤ Nmax`. -/
def Nmax : ℕ := 450000

/-- Pruning threshold (`10^-16`): smaller stored masses are moved down to state `1`. -/
def cut : ℕ := 10 ^ 24

/-- Largest exact-mode height cap (the truncation level `H` must be at least this). -/
def Hnum : ℕ := 30

/-- Ceiling division. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

abbrev Meas := List (ℕ × ℕ)

/-- Merge two lists, adding weights of equal states (sorted inputs give a sorted output;
soundness does not need sortedness). `fuel` bounds the recursion. -/
def mergeAdd (fuel : ℕ) : Meas → Meas → Meas :=
  Nat.rec (motive := fun _ => Meas → Meas → Meas) (fun l1 l2 => l1 ++ l2)
    (fun _ ih l1 l2 =>
      List.casesOn (motive := fun _ => Meas) l1 l2 (fun p1 t1 =>
        List.casesOn (motive := fun _ => Meas) l2 l1 (fun p2 t2 =>
          cond (Nat.blt p1.1 p2.1) (p1 :: ih t1 l2)
            (cond (Nat.blt p2.1 p1.1) (p2 :: ih l1 t2) ((p1.1, p1.2 + p2.2) :: ih t1 t2)))))
    fuel

/-- Length (recursor form). -/
def len (l : Meas) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => ih + 1) l

/-- Merge with sufficient fuel (any fuel is sound). -/
def merge (l1 l2 : Meas) : Meas := mergeAdd (len l1 + len l2) l1 l2

/-- Push states by `n ↦ m * n`, scale weights by `x / S` (rounded up), drop states `> Nmax`. -/
def pushMul (m x : ℕ) (l : Meas) : Meas :=
  List.rec (motive := fun _ => Meas) []
    (fun p _ ih => cond (Nat.ble (m * p.1) Nmax) ((m * p.1, cdiv (p.2 * x) S) :: ih) ih) l

/-- Push states by `n ↦ n + b`, scale weights by `x / S` (rounded up), drop states `> Nmax`. -/
def pushAdd (b x : ℕ) (l : Meas) : Meas :=
  List.rec (motive := fun _ => Meas) []
    (fun p _ ih => cond (Nat.ble (p.1 + b) Nmax) ((p.1 + b, cdiv (p.2 * x) S) :: ih) ih) l

/-- Split off small masses (weight `< cut`, state `≥ 1`): returns (moved mass, kept list). -/
def pruneAux (l : Meas) : ℕ × Meas :=
  List.rec (motive := fun _ => ℕ × Meas) (0, [])
    (fun p _ ih => cond (Nat.blt p.2 cut && Nat.ble 1 p.1) (ih.1 + p.2, ih.2) (ih.1, p :: ih.2)) l

/-- Move small masses down to state `1`. -/
def prune (ν : Meas) : Meas :=
  merge [(1, (pruneAux ν).1)] (pruneAux ν).2

/-- Middle and top height masses: entries `a = i, …, i+k-1` with mass `⌈S C (p-1)/p^{a+1}⌉`,
then the top atom `a = i + k` with mass `⌈S C / p^{i+k}⌉`, where `C = Cn/Cd`. -/
def hlist (p Cn Cd : ℕ) (k : ℕ) : ℕ → Meas :=
  Nat.rec (motive := fun _ => ℕ → Meas) (fun i => [(i, cdiv (S * Cn) (Cd * p ^ i))])
    (fun _ ih i => (i, cdiv (S * Cn * (p - 1)) (Cd * p ^ (i + 1))) :: ih (i + 1)) k

/-- Truncated height masses at prime `p`, cap constant `C = Cn/Cd ≤ p`, numerical cap `c ≥ 1`:
`(a, ⌈S·P(min(K,c) = a)⌉)` for `a = 0, …, c`. -/
def heights (p Cn Cd c : ℕ) : Meas :=
  (0, cdiv (S * (p * Cd - Cn)) (p * Cd)) :: hlist p Cn Cd (c - 1) 1

/-- Multiply the stored law by an independent factor `1 + min(K, c)` with masses `hs`. -/
def expandRaw (ν hs : Meas) : Meas :=
  List.rec (motive := fun _ => Meas) []
    (fun ax _ ih => merge (pushMul (1 + ax.1) ax.2 ν) ih) hs

/-- `expandRaw`, then prune. -/
def expand (ν hs : Meas) : Meas := prune (expandRaw ν hs)

/-- Add an independent `min(K, c)` with masses `hs` (used only for the T3 seed). -/
def expandAdd (ν hs : Meas) : Meas :=
  prune (List.rec (motive := fun _ => Meas) []
    (fun ax _ ih => merge (pushAdd ax.1 ax.2 ν) ih) hs)

/-- `L(m) = ∑_{(n,w) ∈ ν} w · (T + 1 - m n)_+`. -/
def Lval (ν : Meas) (T m : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => p.2 * (T + 1 - m * p.1) + ih) ν

/-- Nine numbers indexed by the multiplier states `1, 2, 3, 4, 6, 8, 9, 12, 16`. -/
structure V where
  w1 : ℕ
  w2 : ℕ
  w3 : ℕ
  w4 : ℕ
  w6 : ℕ
  w8 : ℕ
  w9 : ℕ
  w12 : ℕ
  w16 : ℕ
  deriving Repr, DecidableEq

/-- Unit multiplier law. -/
def V.unit : V := ⟨S, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Multiply the multiplier law by `1 + min(K,2)` with masses `a0, a1, a2` (scale `S`),
moving products above `16` down to the largest state below them. -/
def V.step (a0 a1 a2 : ℕ) (v : V) : V :=
  ⟨cdiv (v.w1 * a0) S,
   cdiv (v.w2 * a0 + v.w1 * a1) S,
   cdiv (v.w3 * a0 + v.w1 * a2) S,
   cdiv (v.w4 * a0 + v.w2 * a1) S,
   cdiv (v.w6 * a0 + v.w3 * a1 + v.w2 * a2) S,
   cdiv (v.w8 * a0 + v.w4 * a1) S,
   cdiv (v.w9 * a0 + v.w3 * a2) S,
   cdiv (v.w12 * a0 + v.w6 * a1 + v.w4 * a2) S,
   cdiv (v.w16 * (a0 + a1 + a2) + (v.w8 + v.w9 + v.w12) * a1 + (v.w6 + v.w8 + v.w9 + v.w12) * a2) S⟩

/-- `∑_s w_s · L_s`. -/
def V.dot (v L : V) : ℕ :=
  v.w1 * L.w1 + v.w2 * L.w2 + v.w3 * L.w3 + v.w4 * L.w4 + v.w6 * L.w6 + v.w8 * L.w8 +
    v.w9 * L.w9 + v.w12 * L.w12 + v.w16 * L.w16

/-- The nine `L` values of `ν` at threshold `T`. -/
def Lvec (ν : Meas) (T : ℕ) : V :=
  ⟨Lval ν T 1, Lval ν T 2, Lval ν T 3, Lval ν T 4, Lval ν T 6, Lval ν T 8, Lval ν T 9,
    Lval ν T 12, Lval ν T 16⟩

/-- Materialise `ν ⊗ v` (then prune). -/
def materializeV (ν : Meas) (v : V) : Meas :=
  prune (merge (pushMul 1 v.w1 ν) (merge (pushMul 2 v.w2 ν) (merge (pushMul 3 v.w3 ν)
    (merge (pushMul 4 v.w4 ν) (merge (pushMul 6 v.w6 ν) (merge (pushMul 8 v.w8 ν)
      (merge (pushMul 9 v.w9 ν) (merge (pushMul 12 v.w12 ν) (pushMul 16 v.w16 ν)))))))))

/-- Checker state at block boundaries. -/
structure St where
  ν : Meas
  M1 : ℕ
  M3 : ℕ
  acc : ℕ
  deriving Repr, DecidableEq

/-- Trial-division primality test for small `n` (divisors `d` with `d² ≤ n`). -/
def noSmallDiv (n : ℕ) (k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih d => cond (Nat.blt n (d * d)) true (cond (Nat.beq (n % d) 0) false (ih (d + 1)))) k

/-- `1010!` (the checker's primality modulus). -/
def F1010 : ℕ := Nat.factorial 1010

/-- Primality test used by the checker (`F` is `1010!`). -/
def isPrimeK (F n : ℕ) : Bool :=
  cond (Nat.blt n 2) false (cond (Nat.ble n 1010) (noSmallDiv n 40 2) (Nat.beq (Nat.gcd n F) 1))

/-- Side conditions at a prime `n` with threshold `T`: `T + 3 ≤ n`, `C = (n-1)/(n-2-T) ≤ n`,
`T ≤ Nmax`. -/
def okPrime (n T : ℕ) : Bool :=
  Nat.ble (T + 3) n && Nat.ble (n - 1) (n * (n - 2 - T)) && Nat.ble T Nmax

/-- Stage charge numerator check: `(M1 S + low - (1+T) S²)/(S·Cd)` rounded up, if nonnegative. -/
def chargeOf (M1 low T Cd : ℕ) : Option ℕ :=
  cond (Nat.ble ((1 + T) * S * S) (M1 * S + low))
    (some (cdiv (M1 * S + low - (1 + T) * S * S) (S * Cd))) none

/-- Mean update: `M1 · (1 + C/(n-1))`, rounded up. -/
def m1Step (M1 n Cn Cd : ℕ) : ℕ := cdiv (M1 * (Cd * (n - 1) + Cn)) (Cd * (n - 1))

/-- Third-moment update: `M3 · (1 + C (7n² - 2n + 1)/(n-1)³)`, rounded up. -/
def m3Step (M3 n Cn Cd : ℕ) : ℕ :=
  cdiv (M3 * (Cd * (n - 1) ^ 3 + Cn * (7 * n ^ 2 - 2 * n + 1))) (Cd * (n - 1) ^ 3)

/-- One exact-mode prime stage. -/
def primeE (n T c : ℕ) (st : St) : Option St :=
  cond (okPrime n T)
    (Option.rec (motive := fun _ => Option St) none
      (fun ch => some ⟨expand st.ν (heights n (n - 1) (n - 2 - T) c),
        m1Step st.M1 n (n - 1) (n - 2 - T), m3Step st.M3 n (n - 1) (n - 2 - T), st.acc + ch⟩)
      (chargeOf st.M1 (S * Lval st.ν T 1) T (n - 2 - T)))
    none

/-- Exact-mode loop over `k` odd numbers starting at `n`. -/
def runE (F T c : ℕ) (k : ℕ) : ℕ → St → Option St :=
  Nat.rec (motive := fun _ => ℕ → St → Option St) (fun _ st => some st)
    (fun _ ih n st =>
      cond (isPrimeK F n)
        (Option.rec (motive := fun _ => Option St) none (fun st' => ih (n + 2) st')
          (primeE n T c st))
        (ih (n + 2) st)) k

/-- Vector-mode working state. -/
structure VS where
  v : V
  M1 : ℕ
  M3 : ℕ
  acc : ℕ
  deriving Repr, DecidableEq

/-- One vector-mode prime stage (`L` = cached `L` values of the block-start law). -/
def primeV (n T : ℕ) (L : V) (s : VS) : Option VS :=
  cond (okPrime n T)
    (Option.rec (motive := fun _ => Option VS) none
      (fun ch => some ⟨V.step (cdiv (S * (n * (n - 2 - T) - (n - 1))) (n * (n - 2 - T)))
          (cdiv (S * (n - 1) * (n - 1)) ((n - 2 - T) * n ^ 2))
          (cdiv (S * (n - 1)) ((n - 2 - T) * n ^ 2)) s.v,
        m1Step s.M1 n (n - 1) (n - 2 - T), m3Step s.M3 n (n - 1) (n - 2 - T), s.acc + ch⟩)
      (chargeOf s.M1 (V.dot s.v L) T (n - 2 - T)))
    none

/-- Vector-mode loop over `k` odd numbers starting at `n`. -/
def runV (F T : ℕ) (L : V) (k : ℕ) : ℕ → VS → Option VS :=
  Nat.rec (motive := fun _ => ℕ → VS → Option VS) (fun _ s => some s)
    (fun _ ih n s =>
      cond (isPrimeK F n)
        (Option.rec (motive := fun _ => Option VS) none (fun s' => ih (n + 2) s')
          (primeV n T L s))
        (ih (n + 2) s)) k

/-- A block: odd numbers in `[start, stop)`, threshold `T`; `c = 0` means vector mode,
`1 ≤ c ≤ Hnum` exact mode with height cap `c`. -/
structure Blk where
  start : ℕ
  stop : ℕ
  T : ℕ
  c : ℕ
  deriving Repr, DecidableEq

/-- Run one block. -/
def runBlock (F : ℕ) (b : Blk) (st : St) : Option St :=
  cond (Nat.beq (b.start % 2) 1 && Nat.beq (b.stop % 2) 1 && Nat.ble b.start b.stop &&
      Nat.ble b.c Hnum)
    (cond (Nat.beq b.c 0)
      (Option.rec (motive := fun _ => Option St) none
        (fun s => some ⟨materializeV st.ν s.v, s.M1, s.M3, s.acc⟩)
        (runV F b.T (Lvec st.ν b.T) ((b.stop - b.start) / 2) b.start ⟨V.unit, st.M1, st.M3, st.acc⟩))
      (runE F b.T b.c ((b.stop - b.start) / 2) b.start st))
    none

/-- Run contiguous blocks starting at `n`; returns the final state and end point. -/
def runBlocks (F : ℕ) (bs : List Blk) : ℕ → St → Option (ℕ × St) :=
  List.rec (motive := fun _ => ℕ → St → Option (ℕ × St)) (fun n st => some (n, st))
    (fun b _ ih n st =>
      cond (Nat.beq b.start n)
        (Option.rec (motive := fun _ => Option (ℕ × St)) none (fun st' => ih b.stop st')
          (runBlock F b st))
        none) bs

/-- Block schedule: the threshold of the first block containing `p` (`0` if none). -/
def Tof : List Blk → ℕ → ℕ
  | [], _ => 0
  | b :: bs, p => if b.start ≤ p ∧ p < b.stop then b.T else Tof bs p

/-- Seed states (stage `5` for T1, stage `7` for T2/T3). -/
def seedT1 : St := ⟨expand [(1, S)] (heights 3 3 2 1), 3 * S / 2, 9 * S / 2, 0⟩
def seedT2 : St := ⟨expand [(1, S)] (heights 3 2 1 Hnum), 2 * S, 31 * S / 2, 0⟩
def seedT3 : St :=
  ⟨expandAdd (expand [(1, S)] (heights 3 9 5 2)) (heights 5 4 3 Hnum), cdiv (32 * S) 15,
    321 * S / 8, 0⟩

end M5

end SchroederCovering
