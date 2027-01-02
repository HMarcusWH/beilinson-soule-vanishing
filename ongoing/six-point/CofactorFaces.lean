import CofactorFinite

/-!
Finite subgroups covering all but one change of face pass to the generated group.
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


theorem finite_pull {K : Type} [Group K] {f : G →* K} (hf : Function.Injective f)
    (H : Subgroup K) [Finite H] : Finite (H.comap f) :=
  Finite.of_injective (fun x : H.comap f => (⟨f x.val,x.property⟩ : H))
    fun _ _ he => Subtype.ext (hf (congrArg (fun y : H => y.val) he))

theorem faces_closure (U : Fin d → Subgroup G) (hu : ∀ i, Finite (U i))
    {S : Set G} (h : S ⊆ moves U) : Faces (Subgroup.closure S) d := by
  let L := Subgroup.closure S
  let V := fun i => (U i).comap L.subtype
  have hv (i) : Finite (V i) := finite_pull L.subtype_injective (U i)
  let W := Subgroup.closure (moves V)
  have he : L ≤ W.map L.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    let y : L := ⟨x,Subgroup.subset_closure hx⟩
    obtain ⟨i,hi⟩ := h hx
    exact ⟨y,Subgroup.subset_closure (show y ∈ moves V from ⟨i,hi⟩),rfl⟩
  refine ⟨V,hv,top_unique ?_⟩
  intro x _
  obtain ⟨y,hy,hyx⟩ := he x.property
  rwa [← (show y = x from Subtype.ext hyx)]

#print axioms finite_pull
#print axioms faces_closure

end WeightProof.Cofactor
