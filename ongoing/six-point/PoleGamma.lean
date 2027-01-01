import PoleBlock

/-!
The quotient-valued representation of the rational-function linear group.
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


abbrev More (ι : Type) := ι ⊕ Fin 1

def correct {E : Type} [Field E] (g : GeneralLinearGroup ι E) :
    Matrix (More ι) (More ι) E :=
  fromBlocks g.val 0 0 (diagonal (fun _ => g.val.det⁻¹))

theorem correct_one {E : Type} [Field E] :
    correct (1 : GeneralLinearGroup ι E) = 1 := by
  rw [correct,Units.val_one,det_one,inv_one,diagonal_one,fromBlocks_one]

theorem correct_mul {E : Type} [Field E] (g h : GeneralLinearGroup ι E) :
    correct (g*h) = correct g * correct h := by
  rw [correct,correct,correct,Units.val_mul,det_mul,mul_inv,fromBlocks_multiply,
      diagonal_mul_diagonal]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]

theorem correct_det {E : Type} [Field E] (g : GeneralLinearGroup ι E) :
    (correct g).det = 1 := by
  have hn := show g.val.det ≠ 0 from (GeneralLinearGroup.det g).ne_zero
  rw [correct,det_fromBlocks_zero₂₁,det_fin_one,diagonal_apply_eq,mul_inv_cancel₀ hn]

variable [Nonempty ι]

theorem corrected_lift (g : GeneralLinearGroup ι (Kt F)) :
    Made (correct g) :=
  made_special _ (correct_det g)

def chosen (g : GeneralLinearGroup ι (Kt F)) : (Board F (More ι))ˣ :=
  Classical.choose (corrected_lift g)

theorem chosen_spec (g : GeneralLinearGroup ι (Kt F)) :
    Mark (correct g) (chosen g).val :=
  Classical.choose_spec (corrected_lift g)

def gamma (F ι : Type) [Field F] [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    GeneralLinearGroup ι (Kt F) →* Out F (Vec F (More ι)) where
  toFun g := collapse _ _ (block _ _ (chosen g))
  map_one' := by
    have h := chosen_spec (1 : GeneralLinearGroup ι (Kt F))
    rw [correct_one] at h
    rw [block_same _ 1 (mark_diff h mark_one),map_one,map_one]
  map_mul' g h := by
    have he := chosen_spec (g*h)
    rw [correct_mul] at he
    rw [← map_mul,← map_mul]
    exact block_same _ _ (mark_diff he (mark_mul (chosen_spec g) (chosen_spec h)))

theorem gamma_spec {g : GeneralLinearGroup ι (Kt F)}
    {u : (Board F (More ι))ˣ} (hu : Mark (correct g) u.val) :
    gamma F ι g = collapse _ _ (block _ _ u) :=
  block_same _ _ (mark_diff (chosen_spec g) hu)

#print axioms correct_one
#print axioms correct_mul
#print axioms correct_det
#print axioms corrected_lift
#print axioms chosen_spec
#print axioms gamma_spec

end WeightProof.Pole
