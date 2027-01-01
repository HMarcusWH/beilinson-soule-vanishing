import CofactorModule

/-!
Positive characteristic gives finite image in every representation below the number of colours.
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


theorem finite_ring {R : Type} [CommRing R] [Algebra R F] [Finite R]
    {f : G →* Single F m} (h : Model R f) : Finite f.range := by
  obtain ⟨L,hL,hj,hs⟩ := h
  let : Module.Finite R L := Module.Finite.of_fg hL
  let : Finite L := Module.finite_of_finite R
  have hm (x : f.range) (j : Fin m) : x.val.val.col j ∈ L := by
    obtain ⟨g,hg⟩ := x.property
    rw [← hg,← mulVec_single_one]
    exact hs g _ (hj j)
  let t (x : f.range) (j : Fin m) : L := ⟨_,hm x j⟩
  apply Finite.of_injective t
  intro x y he
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact congrFun (congrArg Subtype.val (congrFun he j)) i

theorem finite_image (hf : Faces G d) (h : m < d) (f : G →* Single F m)
    (hp : ringChar F ≠ 0) : Finite f.range := by
  let : NeZero (ringChar F) := ⟨hp⟩
  let : Algebra (ZMod (ringChar F)) F :=
    (ZMod.castHom (dvd_refl (ringChar F)) F).toAlgebra
  exact finite_ring (of_faces (ZMod (ringChar F)) hf h f)

theorem finite_group {U : Subgroup (Single F m)} (hf : Faces U d)
    (h : m < d) (hp : ringChar F ≠ 0) : Finite U := by
  let : Finite U.subtype.range := finite_image hf h U.subtype hp
  exact Finite.of_injective (fun x : U => (⟨x.val,x,rfl⟩ : U.subtype.range))
    (fun _ _ he => Subtype.ext (congrArg (fun z : U.subtype.range => z.val) he))

#print axioms finite_ring
#print axioms finite_image
#print axioms finite_group

end WeightProof.Cofactor
