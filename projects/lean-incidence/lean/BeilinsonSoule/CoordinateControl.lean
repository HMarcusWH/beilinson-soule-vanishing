module

public import BeilinsonSoule.CoordinateBoundary

/-!
Comparison with completion. The shift control uses the first band
of the native calculation. Every prefix and the full product lift
the delta input. The direct sum does not.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Coordinate

def step (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => a 0
  | n+1 => a (n+1) - a n

def primitive (y : ℕ → ℤ) : ℕ → ℤ
  | 0 => y 0
  | n+1 => primitive y n + y (n+1)

def onSum (a : ℕ → ℤ) := ∃ n, ∀ m ≥ n, a m = 0

def pulse : ℕ → ℤ
  | 0 => 1
  | _+1 => 0

theorem product (y : ℕ → ℤ) : ∃! a, step a = y := by
  refine ⟨primitive y,?_,?_⟩
  · funext n
    cases n <;> simp [step,primitive]
  · intro a h
    funext n
    induction n with
    | zero => exact congrFun h 0
    | succ n ih =>
      have e : a (n+1) - a n = y (n+1) := congrFun h (n+1)
      rw [primitive,← ih,← e]
      abel

theorem each_prefix (y : ℕ → ℤ) (n : ℕ) :
    ∃ a, onSum a ∧ ∀ m < n, step a m = y m := by
  obtain ⟨a,ha,_⟩ := product y
  refine ⟨fun i => if i < n then a i else 0,⟨n,fun i hi => by simp [not_lt.mpr hi]⟩,?_⟩
  intro m hm
  rw [← ha]
  cases m with
  | zero => simp [step,hm]
  | succ m => simp [step,hm,Nat.lt_of_succ_lt hm]

theorem direct_sum : ¬∃ a, onSum a ∧ step a = pulse := by
  rintro ⟨a,⟨n,hn⟩,e⟩
  have one (i : ℕ) : a i = 1 := by
    induction i with
    | zero => exact congrFun e 0
    | succ m ih =>
      have h : a (m+1)-a m = 0 := congrFun e (m+1)
      exact (sub_eq_zero.mp h).trans ih
  exact one_ne_zero ((one n).symm.trans (hn n le_rfl))

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- Every cycle that can be moved to each depth belongs to the
intersection of the induced filtration modulo boundaries. -/
theorem deep {Z M : Submodule ℚ W} (le : M ≤ Z) (J : ℕ → Submodule ℚ W)
    (move : ∀ z ∈ Z, ∀ b, ∃ y ∈ Z, y - z ∈ M ∧ y ∈ J b) :
    (⨅ b, M ⊔ Z ⊓ J b) = Z := by
  refine le_antisymm ?_ ?_
  · exact iInf_le_of_le 0 (sup_le le inf_le_left)
  · refine le_iInf fun b z hz => ?_
    obtain ⟨y,hy,k,m⟩ := move z hz b
    exact Submodule.mem_sup.mpr ⟨-(y-z),M.neg_mem k,y,⟨hy,m⟩,by abel⟩

end BeilinsonSoule.Coordinate
