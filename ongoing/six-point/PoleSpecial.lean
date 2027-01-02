import PoleMatrix

/-!
Every special matrix admits an invertible polynomial-operator lift.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]


open Matrix.SpecialLinearGroup

theorem pair_formula {E : Type} [Field E] {i j : ι} (h : i ≠ j) {a : E} (ha : a ≠ 0) :
    (diag2n h a ha).val =
      Matrix.transvection i j (a-1) * Matrix.transvection j i 1 *
        Matrix.transvection i j (a⁻¹-1) * Matrix.transvection j i (-a) := by
  rw [diag2n_coe]
  ext k l
  rcases eq_or_ne l i with hl|hl
  · subst l
    rw [mul_transvection_apply_same,mul_transvection_apply_of_ne _ _ _ _ h,
      mul_transvection_apply_same,mul_transvection_apply_same,
      mul_transvection_apply_of_ne _ _ _ _ h.symm,mul_transvection_apply_same]
    rcases eq_or_ne k i with hk|hk
    · subst k
      simp [Matrix.transvection,one_apply,h,h.symm,ha]
      field_simp
      ring
    rcases eq_or_ne k j with hk'|hk'
    · subst k
      simp [Matrix.transvection,one_apply,h,h.symm,ha]
    simp [Matrix.transvection,one_apply,h.symm,hk,hk',Ne.symm hk]
  rcases eq_or_ne l j with hl'|hl'
  · subst l
    rw [mul_transvection_apply_of_ne _ _ _ _ hl,mul_transvection_apply_same,
      mul_transvection_apply_of_ne _ _ _ _ h.symm,mul_transvection_apply_same]
    rcases eq_or_ne k i with hk|hk
    · subst k
      simp [Matrix.transvection,one_apply,h,h.symm]
      field_simp
      ring
    rcases eq_or_ne k j with hk'|hk'
    · subst k
      simp [Matrix.transvection,one_apply,h,h.symm]
    simp [Matrix.transvection,one_apply,h.symm,hk,hk',Ne.symm hk]
  rw [mul_transvection_apply_of_ne _ _ _ _ hl,mul_transvection_apply_of_ne _ _ _ _ hl',
    mul_transvection_apply_of_ne _ _ _ _ hl]
  by_cases hk : k=l
  · subst k
    simp [Matrix.transvection,one_apply,hl,hl',Ne.symm hl']
  simp [Matrix.transvection,one_apply,hk,Ne.symm hl']

theorem made_special [Nontrivial ι] (A : Matrix ι ι (Kt F)) (h : A.det=1) : Made A := by
  refine diagonal_transvection_induction' (fun g : SpecialLinearGroup ι (Kt F) =>
    Made g.val) ⟨A,h⟩ ?_ ?_ ?_
  · intro i j hij c hc
    rw [pair_formula hij hc]
    exact made_mul (made_mul (made_mul (made_trans hij _) (made_trans hij.symm _))
      (made_trans hij _)) (made_trans hij.symm _)
  · intro i j hij a
    exact made_trans hij a
  · intro a b ha hb
    exact made_mul ha hb

#print axioms pair_formula
#print axioms made_special

end WeightProof.Pole
