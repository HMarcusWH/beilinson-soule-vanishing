import NewtonDual
import NewtonUnpad

/-!
Identity padding multiplies the exterior series by a known unit.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Newton

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}

open Polynomial

open Matrix

def withdraw (h : n ≤ m) : Fun m →ₗ[ℚ] Fun n where
  toFun f g := f (Mat.pad ℚ h g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem withdraw_lambda (h : n ≤ m) (i : ℕ) :
    withdraw h (PolyRep.coeff m i) = ((lambda m i).comp (PolyRep.pad h)).char := by
  rw [coeff_lambda]
  rfl

theorem det_block (A : Mat ℚ n) (B : Mat ℚ m) :
    (Mat.block ℚ n m (A,B)).det = A.det * B.det := by
  change ((fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).det = _
  rw [det_submatrix_equiv_self,det_fromBlocks_zero₂₁]

theorem value_block (A : Mat ℚ n) (B : Mat ℚ m) (a : ℚ) :
    PolyRep.value (n+m) a (Mat.block ℚ n m (A,B)) =
      PolyRep.value n a A * PolyRep.value m a B := by
  unfold PolyRep.value
  rw [← det_block]
  congr 1
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [Mat.block_LL,Mat.block_LR,Mat.block_RL,Mat.block_RR,Matrix.one_apply]
  all_goals
    intro he
    have ht := congrArg Fin.val he
    simp at ht
    omega

theorem withdraw_value (h : n ≤ m) (a : ℚ) :
    withdraw h (PolyRep.value m a) = (1+a)^(m-n) • PolyRep.value n a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  funext g
  change PolyRep.value (n+k) a (Mat.pad ℚ (Nat.le_add_right n k) g) =
    (1+a)^(n+k-n) • PolyRep.value n a g
  rw [Mat.pad_add,value_block,value_at_one,smul_eq_mul,Nat.add_sub_cancel_left,mul_comm]

theorem series_pad (h : n ≤ m) (E : Fun n →ₗ[ℚ] K F d) (l : K F d →ₗ[ℚ] ℚ) :
    series (E.comp (withdraw h)) l = (1+X)^(m-n) * series E l := by
  apply Polynomial.funext
  intro a
  change eval a (evaluated _ _) = eval a (_ * evaluated _ _)
  rw [evaluated_value,LinearMap.comp_apply,withdraw_value,map_smul,map_smul,
    eval_mul,eval_pow,eval_add,eval_one,eval_X,evaluated_value,smul_eq_mul]

theorem series_extract (h : n ≤ m) (E : Fun n →ₗ[ℚ] K F d) (l : K F d →ₗ[ℚ] ℚ) :
    unpad n (m-n) (sample n 1 (series (E.comp (withdraw h)) l)) = series E l := by
  rw [series_pad,unpad_spec (series_degree ..)]

#print axioms withdraw_lambda
#print axioms det_block
#print axioms value_block
#print axioms withdraw_value
#print axioms series_pad
#print axioms series_extract

end WeightProof.Newton
