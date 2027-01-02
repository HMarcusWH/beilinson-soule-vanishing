import CofactorPreimage

/-!
Two numerical sufficient tests for retaining more colours than a specified rank after pullback.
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

def Budget (L : Subgroup G) (d m : ℕ) : Prop :=
  m + Nat.card (G ⧸ L) ≤ d ∨ (L.Normal ∧ Nat.card (G ⧸ L) < 2^(d-m))

theorem faces_budget (h : Faces G d) (L : Subgroup G) [L.FiniteIndex] (hb : Budget L d m) :
    Faces L (m+1) := by
  rcases hb with hh | ⟨_,hh⟩
  · exact faces_index h L hh
  · exact faces_normal h L hh

theorem cover_budget (h : Faces G d) (hc : Fibre.Cover φ) (hb : Budget φ.range d m) :
    Faces H (m+1) := by
  have := hc.image
  exact faces_range (faces_budget h _ hb) hc.kernel

theorem pos_cover_finite (hf : ringChar F ≠ 0) (h : Faces G d) (hc : Fibre.Cover φ)
    (hb : Budget φ.range d m) (f : H →* Single F m) :
    Finite f.range :=
  finite_image (cover_budget h hc hb) (Nat.lt_succ_self m) f hf

#print axioms faces_budget
#print axioms cover_budget
#print axioms pos_cover_finite

end WeightProof.Cofactor
