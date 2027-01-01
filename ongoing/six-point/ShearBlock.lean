import ShearRing
import ShearEquality

/-! Block semisimplification in rational homology over every field. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Shear

open WeightProof.Modular WeightProof.Anchor

variable {R : Type} [Ring R] {e x y : R} {G : Type} [Group G] {d : ℕ}

variable {f : G →* Rˣ}

theorem erase_normalizes (h : Preserves e f) : Normalizes (eraseRep h) (shear e) := by
  intro a b hb
  exact shear_normal (show e*(eraseRep h a).val = (eraseRep h a).val*e from erase_comm (h a)) hb

theorem erase_diff (h : Preserves e f) (a : G) : (eraseRep h a)⁻¹ * f a ∈ shear e := by
  apply shear_mem (show e*(eraseRep h a).val = (eraseRep h a).val*e from erase_comm (h a))
  rw [erase_val,erase,sub_sub_cancel]
  exact h a

variable (F : Type) [Field F] [Algebra F R]

theorem twice_off (h2 : (2 : F) = 0) (a : shear e) : a*a = 1 := by
  apply Subtype.ext
  apply Units.ext
  obtain ⟨x,hx,h⟩ := shear_decompose _ _ a.property
  have he : x+x = 0 := by rw [← two_smul F x,h2,zero_smul]
  change a.val.val * a.val.val = (1:R)
  rw [h,add_mul,one_mul,mul_add x,mul_one,square_zero hx hx,add_zero,add_assoc,he,add_zero]

theorem doubles (he : e*e = e) (h2 : (2 : F) ≠ 0) :
    ∃ t : Rˣ, t.val = 1+e := by
  let c := (2 : F)⁻¹
  have hh : c • e + c • e = e := by
    rw [← two_smul F (c • e),smul_smul,show 2*c = 1 from mul_inv_cancel₀ h2,one_smul]
  refine ⟨⟨1+e,1 - c • e,?_,?_⟩,rfl⟩
  · rw [add_mul,one_mul,mul_sub,mul_one,mul_smul_comm,he]
    calc
      _ = 1 + e - (c • e + c • e) := by abel
      _ = _ := by rw [hh,add_sub_cancel_right]
  · rw [mul_add,mul_one,sub_mul,one_mul,smul_mul_assoc,he]
    calc
      _ = 1 + e - (c • e + c • e) := by abel
      _ = _ := by rw [hh,add_sub_cancel_right]

theorem doubles_action {b : Rˣ} (hb : b.val = 1+e) (a : shear e) :
    (b⁻¹)⁻¹ * a.val * b⁻¹ = (a*a).val := by
  rw [inv_inv,mul_inv_eq_iff_eq_mul]
  apply Units.ext
  obtain ⟨x,hx,h⟩ := shear_decompose _ _ a.property
  change b.val * a.val.val = (a.val.val*a.val.val) * b.val
  rw [hb,h,add_mul,one_mul,mul_add e,mul_one,hx.1,add_mul,one_mul,
    mul_add x,mul_one,square_zero hx hx,add_zero,mul_add,mul_one,add_mul,add_mul,hx.2,one_mul]
  abel

theorem doubles_central {b : Rˣ} (hb : b.val = 1+e) (h : Preserves e f) (a : G) :
    eraseRep h a * b⁻¹ = b⁻¹ * eraseRep h a := by
  have hc : b * eraseRep h a = eraseRep h a * b := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,erase_val,hb,add_mul,mul_add,one_mul,mul_one,
      erase_comm (h a)]
  rw [eq_inv_mul_iff_mul_eq,← mul_assoc,hc,mul_inv_cancel_right]

include F in
theorem block_fwd (he : e*e = e) (h : Preserves e f) (d : ℕ) :
    fwd d (eraseRep h) = fwd d f := by
  by_cases h2 : (2 : F) = 0
  · exact shear_fwd (shear_comm e) (erase_normalizes h) (erase_diff h) 1
      (by intro a;simp) (.inr (twice_off F h2)) d
  obtain ⟨b,hb⟩ := doubles F he h2
  exact shear_fwd (shear_comm e) (erase_normalizes h) (erase_diff h) b⁻¹
    (doubles_central hb h) (.inl (doubles_action hb)) d

#print axioms erase_normalizes
#print axioms erase_diff
#print axioms twice_off
#print axioms doubles
#print axioms doubles_action
#print axioms doubles_central
#print axioms block_fwd

end WeightProof.Shear
