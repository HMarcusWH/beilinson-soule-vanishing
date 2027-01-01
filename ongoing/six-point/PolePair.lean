import PoleConjugate

/-!
Scalar twist paired with its inverse on a second block.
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


open PolyRep Stable
open Matrix Polynomial WeightProof.Integral WeightProof.Polar

variable {m : ℕ}


def time (F : Type) [Field F] : (Kt F)ˣ := Units.mk0 _ (jnz (X_ne_zero (R := F)))

theorem time_not_one (F : Type) [Field F] : time F ≠ 1 := by
  intro he
  have hh : j F X = 1 := congrArg Units.val he
  rw [← map_one (j F)] at hh
  have e := congrArg (fun p : Polynomial F => p.coeff 0) (jin hh)
  simp at e

abbrev Source (F : Type) [Field F] (m : ℕ) := (Kt F)ˣ × Single F m

def mainPart (F : Type) [Field F] (m : ℕ) : Source F m →* Single (Kt F) m :=
  twist (MonoidHom.fst _ _) ((SquareGL.map (ground F) m).comp (MonoidHom.snd _ _))

def reversePart (F : Type) [Field F] (m : ℕ) : Source F m →* Single (Kt F) m :=
  (GeneralLinearGroup.scalar _).comp (invMonoidHom.comp (MonoidHom.fst _ _))

def tandem (F : Type) [Field F] (m : ℕ) : Source F m →* Single (Kt F) (m+m) :=
  join (mainPart F m) (reversePart F m)

theorem tandem_left (a : (Kt F)ˣ) :
    mainPart F m (a,1) = GeneralLinearGroup.scalar (Fin m) a := by
  change _ * SquareGL.map _ _ 1 = _
  rw [map_one,mul_one]
  rfl

theorem tandem_right (a : (Kt F)ˣ) :
    reversePart F m (a,1) = GeneralLinearGroup.scalar (Fin m) a⁻¹ := rfl

theorem tandem_det (a : (Kt F)ˣ) :
    (tandem F m (a,1)).val.det = 1 := by
  change ((fromBlocks (mainPart F m (a,1)).val 0 0
    (reversePart F m (a,1)).val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).det = _
  rw [det_submatrix_equiv_self,det_fromBlocks_zero₂₁,tandem_left,tandem_right]
  change ((GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin m) a)) *
    (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin m) a⁻¹))).val = _
  rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,Units.val_one]

theorem tandem_base (g : Single F m) :
    tandem F m (1,g) = SquareGL.map (ground F) _ (basePart F m g) := by
  have hl : mainPart F m (1,g) = SquareGL.map (ground F) m g := by
    change GeneralLinearGroup.scalar (Fin m) (1 : (Kt F)ˣ) * _ = _
    rw [map_one,one_mul]
    rfl
  have hr : reversePart F m (1,g) = 1 := by
    change GeneralLinearGroup.scalar (Fin m) (1 : (Kt F)ˣ)⁻¹ = _
    rw [inv_one,map_one]
  apply Units.ext
  ext i j
  rw [SquareGL.map_val,Matrix.map_apply]
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [-Fin.natAdd_eq_addNat,tandem,basePart,join_LL,join_LR,join_RL,join_RR,
      hl,hr,SquareGL.map_val,one_apply,apply_ite]

theorem corrected_base (g : Single F m) :
    correct (tandem F m (1,g)) = (diagPart g).map (ground F) := by
  rw [tandem_base,diagPart,correct,correct,SquareGL.map_val]
  have h : ((basePart F m g).val.map (ground F)).det =
      ground F ((basePart F m g).val.det) := ((ground F).map_det _).symm
  rw [h]
  ext (i|i) (k|k) <;> simp [Matrix.diagonal_apply,apply_ite]
  simp [Subsingleton.elim i k]

#print axioms time_not_one
#print axioms tandem_left
#print axioms tandem_right
#print axioms tandem_det
#print axioms tandem_base
#print axioms corrected_base

end WeightProof.Pole
