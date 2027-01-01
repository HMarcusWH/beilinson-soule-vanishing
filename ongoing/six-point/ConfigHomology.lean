import ConfigOperation

/-!
The Adams map commutes with the differential, including the zero-dimensional end.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.ConfigK

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open PolyRep

abbrev operation (F : Type) [Field F] (d : ℕ) : Module.End ℚ (Chains F d) :=
  adams F (Fin (d+1))

theorem operation_down (x : Chains F (d+1)) :
    operation F d (down F d x) = down F d (operation F (d+1) x) := by
  simp only [operation,down,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,adams_select]

def onResidue (F : Type) [Field F] (d : ℕ) : Module.End ℚ (Residue F d) :=
  (output F d).liftQ ((output F d).mkQ.comp (operation F d)) (by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,LinearMap.comp_apply,operation_down]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩)

theorem onResidue_mk (x : Chains F d) :
    onResidue F d ((output F d).mkQ x) = (output F d).mkQ (operation F d x) := rfl

theorem onResidue_lower (x : Residue F (d+1)) :
    lower F d (onResidue F (d+1) x) = operation F d (lower F d x) := by
  obtain ⟨x,rfl⟩ := (output F (d+1)).mkQ_surjective x
  exact (operation_down x).symm

def onHomology (F : Type) [Field F] (d : ℕ) : Module.End ℚ (homology F d) :=
  (onResidue F (d+1)).restrict (p := homology F d) (q := homology F d) (by
    intro x h
    change lower F d x = 0 at h
    rw [homology,LinearMap.mem_ker,onResidue_lower,h,map_zero])

theorem onHomology_val (x : homology F d) :
    (onHomology F d x).val = onResidue F (d+1) x.val := rfl

theorem operation_encode (f : G →* Single F n) (x : Chain G) :
    operation F d (encode d (⟨n,f⟩ : Port F G) x) =
      encode d ⟨n*n,tens f f⟩ x - (2 : ℚ) • encode d ⟨wedgeRank n,exterior f⟩ x := by
  rw [expand x]
  simp only [map_sum,map_smul,Finset.smul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_comm (2:ℚ),← smul_sub]
  congr 1
  rw [encode_one,encode_one,encode_one,cellOf,cellOf,cellOf]
  by_cases h : s.len = d
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,operation,expose,adams_letter]
    exact square_comp (atFin d (LinearBar.points s)) f
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,map_zero,smul_zero,sub_zero]

theorem onResidue_encode (f : G →* Single F n) (x : Hom G d) :
    onResidue F d (encodeHom d (⟨n,f⟩ : Port F G) x) =
      encodeHom d ⟨n*n,tens f f⟩ x - (2 : ℚ) • encodeHom d ⟨wedgeRank n,exterior f⟩ x := by
  obtain ⟨x,rfl⟩ := cl_surj d x
  rw [encodeHom_cl,encodeHom_cl,encodeHom_cl,onResidue_mk,operation_encode,map_sub,map_smul]

#print axioms operation_down
#print axioms onResidue_mk
#print axioms onResidue_lower
#print axioms onHomology_val
#print axioms operation_encode
#print axioms onResidue_encode

end WeightProof.ConfigK
