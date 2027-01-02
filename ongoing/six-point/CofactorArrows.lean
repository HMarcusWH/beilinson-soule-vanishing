import CofactorShift

/-!
Two systems of finite sets related by arrows over the same list of colours.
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


def CarriesAllBut (U : Fin d → Subgroup G) (p : Fin d → G) (i : Fin d) (t : G) : Prop :=
  ∀ j, j ≠ i → t * (p j)⁻¹ ∈ U j

def arrows (U : Fin d → Subgroup G) (p : Fin d → G) : Set G :=
  {t | ∃ i, CarriesAllBut U p i t}

def DoubleFaces (G : Type) [Group G] (d : ℕ) : Prop :=
  ∃ (U : Fin d → Subgroup G) (p : Fin d → G),
    (∀ i, Finite (U i)) ∧ (∀ i, ∃ t, CarriesAllBut U p i t) ∧
    1 ∈ arrows U p ∧ Subgroup.closure (arrows U p) = ⊤

variable {U : Fin d → Subgroup G} {p : Fin d → G} {t : G} {i : Fin d}

def target (f : G →* Single F m) (U : Fin d → Subgroup G) (j : Fin d) :=
  cloud f (U j)

def source (f : G →* Single F m) (U : Fin d → Subgroup G) (p : Fin d → G)
    (j : Fin d) : Set (Fin m → F) :=
  {v | (f (p j)).val *ᵥ v ∈ target f U j}

theorem forward (f : G →* Single F m) (h : CarriesAllBut U p i t) :
    Except (source f U p) (target f U) i (f t).val := by
  intro j hj v hv
  have he := cloud_action f (h j hj) _ hv
  rw [mulVec_mulVec,← Units.val_mul,← map_mul,inv_mul_cancel_right] at he
  exact he

theorem backward (f : G →* Single F m) (h : CarriesAllBut U p i t) :
    Except (target f U) (source f U p) i (f t⁻¹).val := by
  intro j hj v hv
  have he := cloud_action f ((U j).inv_mem (h j hj)) _ hv
  rw [_root_.mul_inv_rev,inv_inv,map_mul,Units.val_mul,← mulVec_mulVec] at he
  exact he

theorem overlap {j : Fin d} {s : G} (h : CarriesAllBut U p i t)
    (hs : CarriesAllBut U p j s) (k) (hi : k ≠ i) (hj : k ≠ j) :
    t*s⁻¹ ∈ U k := by
  have he := (U k).mul_mem (h k hi) ((U k).inv_mem (hs k hj))
  rwa [_root_.mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right] at he

theorem neighbours (hd : 3 ≤ d) (h1 : (1:G) ∈ arrows U p) (h : t ∈ arrows U p) :
    ∃ j, t ∈ U j := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h1
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i,j} : Finset _)) (t := Finset.univ) (by
      have := Finset.card_insert_le i ({j} : Finset _)
      simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at *
      omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  exact ⟨k,by simpa using overlap hi hj k hk.1 hk.2⟩

#print axioms forward
#print axioms backward
#print axioms overlap
#print axioms neighbours

end WeightProof.Cofactor
