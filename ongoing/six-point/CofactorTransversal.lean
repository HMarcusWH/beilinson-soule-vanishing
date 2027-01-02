import CofactorFaces

/-!
A transversal in a common intersection lets us keep every colour in that intersection after passing to a subgroup.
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


variable {U : Fin d → Subgroup G} {L : Subgroup G}

def Across (U : Fin d → Subgroup G) (e : Fin (m+1) ↪ Fin d) (L : Subgroup G) : Prop :=
  ∀ x : G, ∃ r : G, (∀ j, r ∈ U (e j)) ∧ r⁻¹ * x ∈ L

def restrictFamily (U : Fin d → Subgroup G) (e : Fin (m+1) ↪ Fin d) (L : Subgroup G) :
    Fin (m+1) → Subgroup L := fun i => (U (e i)).comap L.subtype

theorem on_subset {e : Fin (m+1) ↪ Fin d} {g : G} (h : g ∈ moves U) :
    g ∈ moves (U ∘ e) := by
  obtain ⟨i,hi⟩ := h
  by_cases he : ∃ k, e k = i
  · obtain ⟨k,rfl⟩ := he
    exact ⟨k,fun j hj => hi _ (e.injective.ne hj)⟩
  · exact ⟨0,fun j _ => hi _ (fun h => he ⟨j,h⟩)⟩

theorem step {e : Fin (m+1) ↪ Fin d} (ht : Across U e L)
    {g r : G} (hg : g ∈ moves U) (hr : ∀ j, r ∈ U (e j)) :
    ∃ (s : G) (y : L), (∀ j, s ∈ U (e j)) ∧
        y ∈ moves (restrictFamily U e L) ∧ s * y.val = g * r := by
  obtain ⟨s,hs,hy⟩ := ht (g*r)
  obtain ⟨i,hi⟩ := on_subset (e := e) hg
  refine ⟨s,⟨_,hy⟩,hs,⟨i,fun j hj => ?_⟩,mul_inv_cancel_left _ _⟩
  exact (U (e j)).mul_mem ((U (e j)).inv_mem (hs _))
    ((U (e j)).mul_mem (hi _ hj) (hr _))

theorem inv_move {g : G} (h : g ∈ moves U) : g⁻¹ ∈ moves U := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun j hj => (U j).inv_mem (hi j hj)⟩

#print axioms on_subset
#print axioms step
#print axioms inv_move

end WeightProof.Cofactor
