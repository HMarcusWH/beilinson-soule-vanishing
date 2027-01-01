import PoleShiftValues

/-!
Constant matrices act on polynomials coefficient by coefficient.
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


open Polynomial

def ground (F : Type) [Field F] : F →+* Kt F := (j F).comp C

theorem ground_apply (a : F) : ground F a = j F (C a) := rfl

def coefficient (A : Matrix ι ι F) : Board F ι where
  toFun x := (A.map C) *ᵥ x
  map_add' x y := mulVec_add _ x y
  map_smul' c x := mulVec_smul _ c x

omit [DecidableEq ι] in
theorem coefficient_apply (A : Matrix ι ι F) (x : Vec F ι) (i : ι) :
    coefficient A x i = ∑ j, C (A i j) * x j := rfl

theorem coefficient_one : coefficient (1 : Matrix ι ι F) = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  simp [coefficient_apply,one_apply]

theorem coefficient_mul (A B : Matrix ι ι F) :
    coefficient (A*B) = coefficient A * coefficient B := by
  apply LinearMap.ext
  intro x
  change ((A*B).map C) *ᵥ x = A.map C *ᵥ (B.map C *ᵥ x)
  rw [mulVec_mulVec]
  exact congrArg (fun M => M *ᵥ x) (map_mul (RingHom.mapMatrix (C : F →+* Polynomial F)) A B)

theorem coefficient_entry (A : Matrix ι ι F) (i j : ι) :
    entry (coefficient A) i j = left F (C (A i j)) := by
  apply LinearMap.ext
  intro p
  rw [entry_apply,coefficient_apply]
  change _ = C (A i j) * p
  simp [ins_apply]

theorem coefficient_mark (A : Matrix ι ι F) :
    Mark (A.map (ground F)) (coefficient A) := by
  intro i j
  rw [coefficient_entry,Matrix.map_apply,ground_apply]
  exact rep_left _

omit [DecidableEq ι] in
theorem coefficient_coeff (A : Matrix ι ι F) (x : Vec F ι) (i : ι) (n : ℕ) :
    (coefficient A x i).coeff n = ∑ j, A i j * (x j).coeff n := by
  simp only [coefficient_apply,finsetSum_coeff,coeff_C_mul]

#print axioms ground_apply
#print axioms coefficient_apply
#print axioms coefficient_one
#print axioms coefficient_mul
#print axioms coefficient_entry
#print axioms coefficient_mark
#print axioms coefficient_coeff

end WeightProof.Pole
