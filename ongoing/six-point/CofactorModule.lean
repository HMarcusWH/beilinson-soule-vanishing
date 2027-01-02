import CofactorCover

/-!
Representations of rank below the number of colours preserve a finitely generated module containing the standard basis.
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


variable (R : Type) [CommRing R] [Algebra R F]

def Model (f : G →* Single F m) : Prop :=
  ∃ L : Submodule R (Fin m → F), L.FG ∧ (∀ j : Fin m, Pi.single j 1 ∈ L) ∧
    ∀ g, ∀ v ∈ L, (f g).val *ᵥ v ∈ L

theorem of_faces (hf : Faces G d) (h : m < d) (f : G →* Single F m) : Model R f := by
  obtain ⟨U,hu,hc⟩ := hf
  let V := U ∘ Fin.castLEEmb h
  let S := cloud f ∘ V
  have hS (i : Fin (m+1)) : (S i).Finite := by
    let : Finite (V i) := hu _
    exact finite_cloud f _
  let L := lattice R S
  refine ⟨L,finite_lattice R S hS, standard R S (fun _ => cloud_axis f _),?_⟩
  have ht (g : G) (hg : g ∈ moves U) : ∀ v ∈ L, (f g).val *ᵥ v ∈ L := by
    obtain ⟨i,hi⟩ := restrict_move U h hg
    exact invariant (S := S) R i fun j hj => cloud_action f (hi j hj)
  intro g
  have hg : g ∈ Subgroup.closure (moves U) := hc.symm ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_left with
  | one =>
    intro v hv
    rwa [map_one,Units.val_one,one_mulVec]
  | mul_left g hg y _ ih =>
    intro v hv
    rw [map_mul,Units.val_mul,← mulVec_mulVec]
    exact ht g hg _ (ih _ hv)
  | inv_mul_cancel g hg y _ ih =>
    intro v hv
    rw [map_mul,Units.val_mul,← mulVec_mulVec]
    obtain ⟨i,hi⟩ := hg
    exact ht g⁻¹ ⟨i,fun j hj => (U j).inv_mem (hi j hj)⟩ _ (ih _ hv)

theorem integer_model (hf : Faces G d) (h : m < d) (f : G →* Single F m) :
    Model ℤ f := of_faces ℤ hf h f

#print axioms of_faces
#print axioms integer_model

end WeightProof.Cofactor
