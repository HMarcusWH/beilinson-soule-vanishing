import CofactorAction

/-!
A cover by finite subgroups and an orbit generating set for each colour.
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


def moves (U : Fin d → Subgroup G) : Set G :=
  {g | ∃ i, ∀ j, j ≠ i → g ∈ U j}

def Faces (G : Type) [Group G] (d : ℕ) : Prop :=
  ∃ (U : Fin d → Subgroup G), (∀ j, Finite (U j)) ∧ Subgroup.closure (moves U) = ⊤

def cloud (f : G →* Single F m) (H : Subgroup G) : Set (Fin m → F) :=
  Set.range fun p : H × Fin m => (f p.1.val).val *ᵥ Pi.single p.2 1

theorem finite_cloud (f : G →* Single F m) (H : Subgroup G) [Finite H] :
    (cloud f H).Finite := Set.finite_range _

theorem cloud_axis (f : G →* Single F m) (H : Subgroup G) (j : Fin m) :
    Pi.single j 1 ∈ cloud f H := by
  refine ⟨(1,j),?_⟩
  change (f 1).val *ᵥ _ = _
  rw [map_one,Units.val_one,Matrix.one_mulVec]

theorem cloud_action (f : G →* Single F m) {H : Subgroup G} {g : G}
    (h : g ∈ H) (v : Fin m → F) (hv : v ∈ cloud f H) : (f g).val *ᵥ v ∈ cloud f H := by
  obtain ⟨⟨t,j⟩,rfl⟩ := hv
  refine ⟨(⟨g*t.val,H.mul_mem h t.property⟩,j),?_⟩
  change (f (g*t.val)).val *ᵥ _ = _
  rw [map_mul,Units.val_mul,mulVec_mulVec]

theorem restrict_move (U : Fin d → Subgroup G) (h : m < d) {g : G}
    (hg : g ∈ moves U) : g ∈ moves (U ∘ Fin.castLEEmb h) := by
  obtain ⟨i,hi⟩ := hg
  by_cases he : ∃ k, Fin.castLEEmb h k = i
  · obtain ⟨k,rfl⟩ := he
    exact ⟨k,fun j hj => hi _ ((Fin.castLEEmb h).injective.ne hj)⟩
  · exact ⟨0,fun j _ => hi _ (fun h => he ⟨j,h⟩)⟩

#print axioms finite_cloud
#print axioms cloud_axis
#print axioms cloud_action
#print axioms restrict_move

end WeightProof.Cofactor
