import CoefficientDescend

/-!
The coefficient condition is invariant under passage to a subgroup of finite index and under surjective pullback.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Coefficients

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


open PolyRep WeightProof.Constants
open scoped Pointwise

variable [Algebra k F] {f : G →* Single F n} {g : G →* Single F m}


variable {H : Type} [Group H] {φ : H →* G}

theorem restrict (h : Limited k f) (φ : H →* G) : Limited k (f.comp φ) := by
  obtain ⟨A,hA,hf⟩ := h
  exact ⟨A,hA,fun t => hf (φ t)⟩

theorem finite_index [φ.range.FiniteIndex] (h : Limited k (f.comp φ)) :
    Limited k f := by
  let L := φ.range
  let r (c : G ⧸ φ.range) := Quotient.out c
  obtain ⟨B,hB,hb⟩ := entries k (fun c => (f (r c)).val)
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨B * A,hB.mul hA,fun t => ?_⟩
  let c : G ⧸ L := QuotientGroup.mk t
  have he : (r c)⁻¹ * t ∈ φ.range :=
    QuotientGroup.eq.mp (show QuotientGroup.mk (s := φ.range) (r c) = c from Quotient.out_eq c)
  obtain ⟨y,hy⟩ := he
  rw [show t = r c * φ y by rw [hy,mul_inv_cancel_left], map_mul,Units.val_mul]
  exact product (hb c) (ha y)

theorem index_iff [φ.range.FiniteIndex] : Limited k (f.comp φ) ↔ Limited k f :=
  ⟨finite_index,fun h => restrict h φ⟩

theorem from_cover (k : Type) [Field k] [Algebra k F] (h : Cofactor.Faces G d)
    (hc : Fibre.Cover φ) (hm : 0 < m) (hb : Cofactor.Budget φ.range d m)
    (hφ : Built H F (m+1) (f.comp φ)) : Limited k f := by
  have := hc.image
  exact finite_index (built k (Cofactor.cover_budget h hc hb) (by omega) hφ)

#print axioms restrict
#print axioms finite_index
#print axioms index_iff
#print axioms from_cover

end WeightProof.Coefficients
