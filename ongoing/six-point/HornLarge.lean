import HornConstants

/-!
After the ground field test one need only consider matched inputs whose rank is at least the degree.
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

open WeightProof.Twin

def Large (F : Type) [Field F] (q d : ℕ) : Prop :=
  ∀ (u : Pair F (d+1)), d+1 ≤ u.dim → Paired u.a u.b →
    Possible (row (sieve u q (d+1)).a) (row (sieve u q (d+1)).b)

theorem large_iff [IsAlgClosed F] (hg : Vanishes Qbar q (d+1)) :
    Large F q d ↔ Vanishes F q (d+1) := by
  rw [← universal_iff]
  refine ⟨fun h u hp => ?_,fun h u _ => h u⟩
  by_contra hb
  exact hb (h u (constant_cutoff hg hp hb) hp)

theorem large_pos_iff [Infinite F] (hf : ringChar F ≠ 0) :
    Large F q d ↔ Vanishes F q (d+1) := by
  rw [← universal_iff]
  refine ⟨fun h u hp => ?_,fun h u _ => h u⟩
  by_contra hb
  exact hb (h u (large_pair hp hf hb) hp)

def Arithmetic : Prop :=
  ∀ q : ℕ, 2 ≤ q → Vanishes Qbar q (2*q)

def LargeTest : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k → ∀ q, 2 ≤ q →
    Large (AlgebraicClosure k) q (2*q-1)

theorem large_test_iff : BeilinsonSoule ↔ Arithmetic ∧ LargeTest := by
  constructor
  · intro h
    exact ⟨fun q hq => h _ q _ (by omega) le_rfl,
      fun k _ hk q hq u _ => projected_iff.mp h k hk q hq u⟩
  rintro ⟨hg,h⟩
  apply projected_iff.mpr
  intro k _ hk q hq
  have ha : Vanishes Qbar q (2*q-1+1) := by
    rw [Nat.sub_add_cancel (by omega)]
    exact hg q hq
  exact universal_iff.mpr ((large_iff ha).mp (h k hk q hq))

#print axioms large_iff
#print axioms large_pos_iff
#print axioms large_test_iff

end WeightProof.Horn
