module

public import Mathlib

@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker

/-- Consecutive odd primes needed by the supplied grids. -/
def primes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

def bound : ℕ := 168131152814625

/-- Integer denominators for d and d-t. -/
def dDen (p e : ℕ) : ℕ := p ^ e - 1
def dNum (p e : ℕ) : ℕ := p ^ e * (p - 2) + 1
def lawDen (p e t : ℕ) : ℕ := dNum p e - t * dDen p e

/-- Survival numerators, with the zeroth tail exactly the whole mass. -/
def tailNum (p e t a : ℕ) : ℕ :=
  if a = 0 then lawDen p e t else min (lawDen p e t) (p ^ (e - a) * (p - 1))

/-- The top atom retains the entire remaining tail. -/
def masses (p e t : ℕ) : List ℕ :=
  (List.range e).map (fun a => tailNum p e t a - tailNum p e t (a + 1)) ++ [tailNum p e t e]

structure State where
  den : ℕ
  mean : ℕ
  low : List ℕ
  acc : ℕ
  deriving DecidableEq

def initial (T : ℕ) : State := ⟨1, 1, (List.range (T + 1)).map (fun n => if n = 1 then 1 else 0), 0⟩

def lowCorrection (t : ℕ) (s : State) : ℕ :=
  ((s.low.zipIdx).map (fun (w, n) => w * (1 + t - n))).sum

def step (T p e t : ℕ) (s : State) : State :=
  let A := lawDen p e t
  let law := (masses p e t).zipIdx
  let hinge := s.mean + lowCorrection t s - (1 + t) * s.den
  ⟨s.den * A,
   s.mean * (law.map (fun (w, a) => w * (1 + a))).sum,
   (List.range (T + 1)).map (fun n =>
     (law.map (fun (w, a) => if n % (1 + a) = 0 then w * s.low[n / (1 + a)]! else 0)).sum),
   s.acc * A + hinge * dDen p e⟩

def run (T : ℕ) : List ((ℕ × ℕ) × ℕ) → State → State
  | [], s => s
  | ((p, e), t) :: xs, s => run T xs (step T p e t s)

structure Certificate where
  exponents : List ℕ
  thresholds : List ℕ
  numerator : ℕ
  denominator : ℕ
  deriving DecidableEq

/-- This executable check is not yet a soundness theorem for capStageBound. -/
def check (c : Certificate) : Bool :=
  let grid := primes.zip c.exponents
  let data := grid.zip c.thresholds
  let T := c.thresholds.foldl max 0 + 1
  let s := run T data (initial T)
  decide (c.exponents.length ≤ primes.length) &&
    decide (c.exponents.length = c.thresholds.length) &&
    c.exponents.all (fun e => decide (1 ≤ e)) &&
    data.all (fun ((p, e), t) => decide (t * dDen p e < dNum p e)) &&
    decide ((grid.map (fun (p, e) => p ^ e)).prod < bound) &&
    decide (0 < s.den ∧ s.acc < s.den) &&
    decide (0 < c.denominator ∧ s.acc * c.denominator = s.den * c.numerator)

end SchroederCovering.Capped.Lcm.Checker

#print axioms SchroederCovering.Capped.Lcm.Checker.primes
#print axioms SchroederCovering.Capped.Lcm.Checker.bound
#print axioms SchroederCovering.Capped.Lcm.Checker.dDen
#print axioms SchroederCovering.Capped.Lcm.Checker.dNum
#print axioms SchroederCovering.Capped.Lcm.Checker.lawDen
#print axioms SchroederCovering.Capped.Lcm.Checker.tailNum
#print axioms SchroederCovering.Capped.Lcm.Checker.masses
#print axioms SchroederCovering.Capped.Lcm.Checker.State
#print axioms SchroederCovering.Capped.Lcm.Checker.initial
#print axioms SchroederCovering.Capped.Lcm.Checker.lowCorrection
#print axioms SchroederCovering.Capped.Lcm.Checker.step
#print axioms SchroederCovering.Capped.Lcm.Checker.run
#print axioms SchroederCovering.Capped.Lcm.Checker.Certificate
#print axioms SchroederCovering.Capped.Lcm.Checker.check
