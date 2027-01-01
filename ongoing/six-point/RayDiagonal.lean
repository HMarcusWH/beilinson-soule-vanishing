import RayBase
import RayTransport

/-!
The stabilizer of an ordered pair is a retract of the point stabilizer by keeping the diagonal entries.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Rays

open WeightProof.Frame WeightProof.OneCycle WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 2} {k d : ℕ}


variable {g : SGroup F 2}

abbrev upper (F : Type) [Field F] := fixers (plane F) [pole F 1]

abbrev tor (F : Type) [Field F] := fixers (plane F) [pole F 1,pole F 0]

theorem upper_iff (g : SGroup F 2) : g ∈ upper F ↔ g.val.val 1 0 = 0 := by
  change [turn g.val (pole F 1)] = [pole F 1] ↔ _
  simp [pole_stable g.val (show (1 : Fin 2) ≠ 0 by decide)]

theorem tor_iff (g : SGroup F 2) :
    g ∈ tor F ↔ g.val.val 1 0 = 0 ∧ g.val.val 0 1 = 0 := by
  change [turn g.val (pole F 1),turn g.val (pole F 0)] = [pole F 1,pole F 0] ↔ _
  simp [pole_stable g.val (show (1 : Fin 2) ≠ 0 by decide),
    pole_stable g.val (show (0 : Fin 2) ≠ 1 by decide)]

theorem special_det (g : SGroup F 2) : g.val.val.det = 1 :=
  congrArg Units.val (show GeneralLinearGroup.det g.val = 1 from g.property)

theorem upper_product (hg : g ∈ upper F) : g.val.val 0 0 * g.val.val 1 1 = 1 := by
  have hh := special_det g
  rwa [det_fin_two,(upper_iff g).mp hg,mul_zero,sub_zero] at hh

def keep (g : upper F) : tor F :=
  let M := Matrix.diagonal (Matrix.diag g.val.val.val)
  have he : M.det = 1 := by
    simpa [M,det_fin_two,diagonal_apply] using upper_product g.property
  ⟨fromDet M he,(tor_iff _).mpr (show M 1 0 = 0 ∧ M 0 1 = 0 by simp [M])⟩

theorem keep_eq (g : upper F) (i j : Fin 2) :
    (keep g).val.val.val i j = if i = j then g.val.val.val i i else 0 :=
  Matrix.diagonal_apply _ _ _

def keepMap (F : Type) [Field F] : upper F →* tor F where
  toFun := keep
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    ext i j
    rw [keep_eq]
    change (if i = j then (1 : Mat F 2) i i else 0) = (1 : Mat F 2) i j
    simp [one_apply]
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    change (keep (x*y)).val.val.val = (keep x).val.val.val * (keep y).val.val.val
    ext i j
    have hx := (upper_iff _).mp x.property
    have hy := (upper_iff _).mp y.property
    fin_cases i <;> fin_cases j <;> simp [keep_eq,mul_apply,Fin.sum_univ_two,hx,hy]

theorem tor_upper (F : Type) [Field F] : tor F ≤ upper F :=
  fun _ hg => (upper_iff _).mpr ((tor_iff _).mp hg).1

theorem tor_retract (F : Type) [Field F] : Retracts (tor F) (upper F) := by
  refine ⟨tor_upper _,keepMap F,?_⟩
  intro b hb
  obtain ⟨h0,h1⟩ := (tor_iff _).mp hb
  apply Subtype.ext
  apply Units.ext
  change (keep b).val.val.val = b.val.val.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [keep_eq,h0,h1]

theorem upper_preserves (F : Type) [Field F] :
    Polar.Preserves (n := 1) (m := 1) ((SGroup F 2).subtype.comp (upper F).subtype) := by
  intro g i j
  fin_cases i
  fin_cases j
  exact (upper_iff _).mp g.property

#print axioms upper_iff
#print axioms tor_iff
#print axioms special_det
#print axioms upper_product
#print axioms keep_eq
#print axioms tor_upper
#print axioms tor_retract
#print axioms upper_preserves

end WeightProof.Rays
