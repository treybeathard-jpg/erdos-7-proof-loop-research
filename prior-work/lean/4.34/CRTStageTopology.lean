import CRTPhysicalHistory

namespace PhysicalCRT

variable {M : ℕ}

abbrev Axis (q : M.primeFactors) := ZMod (q.val ^ M.factorization q.val)

def restrictEarlier {i j : ℕ} (hij : i ≤ j) (z : EarlierAxes M j) : EarlierAxes M i :=
  fun p => z ⟨p.val, p.property.trans_le hij⟩

theorem restrictEarlier_prefixAxes {i j : ℕ} (hij : i ≤ j) (z : Axes M) :
    restrictEarlier hij (prefixAxes j z) = prefixAxes i z := rfl

theorem restrictEarlier_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (z : EarlierAxes M k) :
    restrictEarlier hij (restrictEarlier hjk z) = restrictEarlier (hij.trans hjk) z := rfl

/-- Insert one actual prime coordinate into the earlier tuple. -/
def attachAxis (q : M.primeFactors) (z : EarlierAxes M q.val) (x : Axis q) :
    EarlierAxes M (q.val + 1) :=
  fun p => if hp : p.val.val < q.val then z ⟨p.val, hp⟩ else
    have he : p.val = q := Subtype.ext (by
      have hb := p.property
      omega)
    he.symm ▸ x

theorem attachAxis_of_lt (q : M.primeFactors) (z : EarlierAxes M q.val) (x : Axis q)
    (p : EarlierPrime M (q.val + 1)) (hp : p.val.val < q.val) :
    attachAxis q z x p = z ⟨p.val, hp⟩ := by
  simp [attachAxis, hp]

theorem attachAxis_at (q : M.primeFactors) (z : EarlierAxes M q.val) (x : Axis q) :
    attachAxis q z x ⟨q, Nat.lt_succ_self _⟩ = x := by
  simp [attachAxis]

/-- The next prefix is the product of the earlier prefix and the current
axis, and the earlier component is the same actual restriction map. -/
def splitPrimeStage (q : M.primeFactors) : EarlierAxes M (q.val + 1) ≃
    EarlierAxes M q.val × Axis q where
  toFun z := (restrictEarlier (Nat.le_succ _) z, z ⟨q, Nat.lt_succ_self _⟩)
  invFun z := attachAxis q z.1 z.2
  left_inv z := by
    funext p
    change attachAxis q (restrictEarlier (Nat.le_succ _) z)
      (z ⟨q, Nat.lt_succ_self _⟩) p = z p
    by_cases hp : p.val.val < q.val
    · rw [attachAxis_of_lt _ _ _ _ hp]
      rfl
    · have he : p = ⟨q, Nat.lt_succ_self q.val⟩ := Subtype.ext (Subtype.ext (by
        change p.val.val = q.val
        have hb := p.property
        omega))
      subst p
      exact attachAxis_at _ _ _
  right_inv z := by
    apply Prod.ext
    · funext p
      exact attachAxis_of_lt q z.1 z.2 _ p.property
    · exact attachAxis_at q z.1 z.2

theorem splitPrimeStage_prefixAxes (q : M.primeFactors) (z : Axes M) :
    splitPrimeStage q (prefixAxes (q.val + 1) z) = (prefixAxes q.val z, z q) := rfl

/-- Passing an index which is not a prime divisor leaves the prefix
coordinate space unchanged, with no new coordinate or kernel. -/
def skipPrimeStage (i : ℕ) (hi : i ∉ M.primeFactors) :
    EarlierAxes M (i + 1) ≃ EarlierAxes M i where
  toFun := restrictEarlier (Nat.le_succ i)
  invFun z p := z ⟨p.val, by
    have hn : p.val.val ≠ i := fun he => hi (he ▸ p.val.property)
    have hb := p.property
    omega⟩
  left_inv z := by funext p; cases p; rfl
  right_inv z := by funext p; cases p; rfl

theorem skipPrimeStage_prefixAxes (i : ℕ) (hi : i ∉ M.primeFactors) (z : Axes M) :
    skipPrimeStage i hi (prefixAxes (i + 1) z) = prefixAxes i z := rfl

def initialEarlierAxes (M : ℕ) : EarlierAxes M 0 ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ p := False.elim ((Nat.not_lt_zero _) p.property)
  left_inv _ := by funext p; exact False.elim ((Nat.not_lt_zero _) p.property)
  right_inv p := by cases p; rfl

def terminalEarlierAxes (M : ℕ) : EarlierAxes M (M + 1) ≃ Axes M where
  toFun z p := z ⟨p, Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors p.property)⟩
  invFun := prefixAxes _
  left_inv z := by funext p; cases p; rfl
  right_inv _ := rfl

theorem terminalEarlierAxes_prefixAxes (z : Axes M) :
    terminalEarlierAxes M (prefixAxes (M + 1) z) = z := rfl

#print axioms splitPrimeStage
#print axioms splitPrimeStage_prefixAxes
#print axioms skipPrimeStage
#print axioms skipPrimeStage_prefixAxes
#print axioms initialEarlierAxes
#print axioms terminalEarlierAxes

end PhysicalCRT

