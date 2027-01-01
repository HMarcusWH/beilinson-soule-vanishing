import Growth

/-!
The scalar in the fixed rank exterior witness, with the Lean weight
parameter one less than the Adams weight.
-/

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace WeightProof.Scalar

private theorem power (w : ℕ) (hw : 4 ≤ w) : (w : ℤ)^2 ≤ (2 : ℤ)^w := by
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ w hw ih =>
    rw [pow_succ (2 : ℤ) w, Nat.cast_succ]
    have h : (4 : ℤ) ≤ w := by exact_mod_cast hw
    nlinarith [sq_nonneg ((w : ℤ) - 2)]

private theorem large (w : ℕ) (hw : 4 ≤ w) :
    ((2*(w+1) : ℕ) : ℤ) - 2^w ≤ -2 := by
  have h : (4 : ℤ) ≤ w := by exact_mod_cast hw
  push_cast
  nlinarith [power w hw, sq_nonneg ((w : ℤ) - 2)]

/-- The vanishing coefficient occurs only in degree eight. -/
theorem zero_iff (w : ℕ) :
    ((2*(w+1) : ℕ) : ℤ) - 2^w = 0 ↔ w = 3 := by
  by_cases hw : 4 ≤ w
  · have := large w hw
    omega
  have h : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- At every other positive parameter, the coefficient has magnitude at
least two. -/
theorem dichotomy (w : ℕ) (hw : 0 < w) :
    ((2*(w+1) : ℕ) : ℤ) - 2^w = 0 ∨ 2 ≤ (((2*(w+1) : ℕ) : ℤ) - 2^w).natAbs := by
  by_cases h : 4 ≤ w
  · have := large w h
    omega
  have h' : w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases h' with rfl | rfl | rfl <;> decide

/-- An explicit cutoff for the integral input mass estimate. -/
theorem gap (w m : ℕ) (hw : 2*m+4 ≤ w) :
    (((2*(w+1) : ℕ) : ℚ) + 2) * (m : ℚ) <
      |((((2*(w+1) : ℕ) : ℤ) - 2^w : ℤ) : ℚ)| - 1 := by
  have h : 2*(m : ℤ)+4 ≤ (w : ℤ) := by exact_mod_cast hw
  have e : (((2*(w+1) : ℕ) : ℤ) + 2) * (m : ℤ) <
      -(((2*(w+1) : ℕ) : ℤ) - 2^w) - 1 := by
    push_cast
    nlinarith [power w (by omega), mul_nonneg (sub_nonneg.mpr h) (Int.natCast_nonneg w)]
  refine lt_of_lt_of_le ?_ (sub_le_sub (neg_le_abs _) le_rfl)
  exact_mod_cast e

/-- Padding with an identity block preserves all original entries. -/
theorem pad_injective (F : Type) [Field F] {d h : ℕ} (u : d ≤ h) :
    Function.Injective (SquareGL.pad F u) := by
  intro x y he
  refine Units.ext (Matrix.ext fun i j => ?_)
  have e := congrArg (fun z : SquareGL F h => z.val (i.castLE u) (j.castLE u)) he
  simpa [SquareGL.pad_val, Mat.pad_entry, i.isLt, j.isLt] using e

#print axioms zero_iff
#print axioms dichotomy
#print axioms gap
#print axioms pad_injective

end WeightProof.Scalar
