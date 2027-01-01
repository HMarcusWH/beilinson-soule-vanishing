import HornSheets

/-!
Relative cycles from face matchings and their ordinary subgroup lifts.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Horn

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open WeightProof.ConfigK

variable [Fintype I] {U : Subgroup G}

def Across (U : Subgroup G) (x y : I → Fin (d+1) → G) : Prop :=
  ∃ e : Equiv.Perm I, ∀ s, ∃ t ∈ U, ∀ j, y (e s) j = x s j * t

def Cover (U : Subgroup G) (x y : I → Fin (d+2) → G) : Prop :=
  ∀ i : Fin (d+2), Across U (fun s => x s ∘ i.succAbove) (fun s => y s ∘ i.succAbove)

theorem across_rel {x y : I → Fin (d+1) → G} (h : Across U x y) :
    sheets x - sheets y ∈ rel (U : Set G) := by
  obtain ⟨e,he⟩ := h
  have ha := Equiv.sum_comp e (fun s => liftSheet (y s))
  rw [sheets,sheets,← ha,← Finset.sum_sub_distrib]
  refine (rel _).sum_mem fun s _ => ?_
  obtain ⟨t,ht,hu⟩ := he s
  rw [funext hu,lift_shift,← neg_sub]
  exact (rel _).neg_mem (difference ht _)

theorem cover_relative {x y : I → Fin (d+2) → G} (h : Cover U x y) :
    raw (sheets x - sheets y) ∈ rel (U : Set G) := by
  rw [map_sub,sheets_raw,sheets_raw,← Finset.sum_sub_distrib]
  refine (rel _).sum_mem fun i _ => ?_
  rw [← smul_sub]
  exact (rel _).smul_mem _ (across_rel (h i))

theorem cover_origin {x y : I → Fin (d+2) → G} (h : Cover U x y) :
    ComesFrom U (d+1) (Slat.N (sheets x - sheets y)) (2 * Fintype.card I) := by
  obtain ⟨z,hz,he,hb⟩ := from_subgroup
    ((Degree _ _).sub_mem (sheets_degree x) (sheets_degree y)) (cover_relative h)
  refine ⟨z,hz,he,hb.trans ((sub_bound _ _).trans ?_)⟩
  rw [two_mul]
  exact Nat.add_le_add (sheets_bound x) (sheets_bound y)

#print axioms across_rel
#print axioms cover_relative
#print axioms cover_origin

end WeightProof.Horn
