import HornUnbounded

/-!
Only groups with infinite coefficient span need be considered over the algebraic closures of finitely generated fields.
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

theorem matched_bounds [IsAlgClosed F] {U : Subgroup (Single F n)} {a b : ListAt F n (d+1)}
    {φ : H →* U} (ha : Vanishes Twin.Qbar q (d+1)) (h : Tracks U a b)
    (hf : Fails q ⟨n,a,b⟩) (hu : Cofactor.Faces U (d+1)) (hc : Fibre.Cover φ)
    (hm : 0 < m) (hb : Built H F (m+1) (U.subtype.comp φ)) :
    d+1 < m + Nat.card (U ⧸ φ.range) ∧
      (φ.range.Normal → 2^(d+1-m) ≤ Nat.card (U ⧸ φ.range)) := by
  obtain ⟨x,hx⟩ := Copies.primitive_survivor h hf
  exact Coefficients.index_bounds ha x.val hx hu hc hm hb

def GrowthTest : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k → ∀ q, 2 ≤ q →
    UnboundedTest (AlgebraicClosure k) q (2*q-1)

theorem growth_iff : BeilinsonSoule ↔ Arithmetic ∧ GrowthTest := by
  rw [large_test_iff]
  apply and_congr_right
  intro hg
  have he (E : Type) [Field E] [IsAlgClosed E] (q : ℕ) (hq : 2 ≤ q) :
      Large E q (2*q-1) ↔ UnboundedTest E q (2*q-1) := by
    have ha : Vanishes Twin.Qbar q (2*q-1+1) := by
      rw [Nat.sub_add_cancel (by omega)]
      exact hg q hq
    rw [large_iff ha,unbounded_iff (by omega) (by omega) ha]
  exact ⟨fun h k _ hk q hq => (he _ q hq).mp (h k hk q hq),
    fun h k _ hk q hq => (he _ q hq).mpr (h k hk q hq)⟩

#print axioms matched_bounds
#print axioms growth_iff

end WeightProof.Horn
