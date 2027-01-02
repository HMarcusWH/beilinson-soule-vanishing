import HornReduced

/-!
A formulation in a single degree per weight. The arithmetic assertion is explicit.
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

def Frontier : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k → ∀ q, 2 ≤ q →
    Reduced (AlgebraicClosure k) q (2*q-1)

theorem frontier_iff : BeilinsonSoule ↔ Arithmetic ∧ Frontier := by
  rw [large_test_iff]
  apply and_congr_right
  intro hg
  have he (E : Type) [Field E] [IsAlgClosed E] (q : ℕ) (hq : 2 ≤ q) :
      Large E q (2*q-1) ↔ Reduced E q (2*q-1) := by
    have ha : Vanishes Twin.Qbar q (2*q-1+1) := by
      rw [Nat.sub_add_cancel (by omega)]
      exact hg q hq
    rw [large_iff ha,reduced_iff (by omega) (by omega) ha]
  exact ⟨fun h k _ hk q hq => (he _ q hq).mp (h k hk q hq),
    fun h k _ hk q hq => (he _ q hq).mpr (h k hk q hq)⟩

#print axioms frontier_iff

end WeightProof.Horn
