import CofactorNormal
import FibreCover

/-!
Surjections with finite kernel preserve all common-face conditions. Covers cost only their index in the target.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Cofactor

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


variable {H : Type} [Group H] {φ : H →* G}

theorem finite_preimage (hp : Finite φ.ker) (U : Subgroup G) [Finite U] :
    Finite (U.comap φ) := by
  let f := φ.comp (U.comap φ).subtype
  apply (MonoidHom.finite_iff_finite_ker_range f).mpr
  constructor
  · let t : f.ker → φ.ker := fun y => ⟨y.val.val,y.prop⟩
    exact Finite.of_injective t fun x y he =>
      Subtype.ext (Subtype.ext (congrArg (fun z : φ.ker => z.val) he))
  · have hh : f.range ≤ U := by
      rintro _ ⟨y,rfl⟩
      exact y.prop
    exact Finite.of_injective (Subgroup.inclusion hh) (Subgroup.inclusion_injective hh)

theorem faces_onto (h : Faces G (m+1)) (hp : Finite φ.ker) (hs : Function.Surjective φ) :
    Faces H (m+1) := by
  obtain ⟨U,hu,hc⟩ := h
  let V := fun i => (U i).comap φ
  let W := Subgroup.closure (moves V)
  have he : Subgroup.closure (moves U) ≤ W.map φ := by
    refine (Subgroup.closure_le _).mpr ?_
    intro x hx
    obtain ⟨y,rfl⟩ := hs x
    obtain ⟨i,hi⟩ := hx
    exact ⟨y,Subgroup.subset_closure (show y ∈ moves V from ⟨i,hi⟩),rfl⟩
  rw [hc] at he
  refine ⟨V,fun i => finite_preimage hp (U i),top_unique ?_⟩
  intro z _
  obtain ⟨y,hy,hyz⟩ := he (Subgroup.mem_top (φ z))
  have hk : z * y⁻¹ ∈ moves V := by
    refine ⟨0,fun j _ => ?_⟩
    change φ (z * y⁻¹) ∈ U j
    rw [map_mul,map_inv,hyz,mul_inv_cancel]
    exact Subgroup.one_mem _
  have hh := W.mul_mem (Subgroup.subset_closure hk) hy
  rwa [inv_mul_cancel_right] at hh

theorem faces_range (h : Faces φ.range (m+1)) (hp : Finite φ.ker) : Faces H (m+1) := by
  have hh : Finite φ.rangeRestrict.ker := by
    have he : φ.rangeRestrict.ker ≤ φ.ker := by
      intro x hx
      exact congrArg (fun z : φ.range => z.val) (MonoidHom.mem_ker.mp hx)
    exact Finite.of_injective (Subgroup.inclusion he) (Subgroup.inclusion_injective he)
  exact faces_onto h hh φ.rangeRestrict_surjective

#print axioms finite_preimage
#print axioms faces_onto
#print axioms faces_range

end WeightProof.Cofactor
