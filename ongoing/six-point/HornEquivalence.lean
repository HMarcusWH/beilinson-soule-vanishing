import HornDefect

/-!
An equivalent test involving two lists, one auxiliary direct summand, and one new vertex.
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

def Test (F : Type) [Field F] (q d : ℕ) : Prop :=
  ∀ (n : ℕ) (a b : ListAt F n (d+1)), Paired a b →
    Extends (plus q a b) (plus q b a) → Extends (row a) (row b)

theorem test_iff : Test F q d ↔ Vanishing F q d := by
  constructor
  · intro h x he
    obtain ⟨k,n,a,b,hk,hp,hx⟩ := pair_class x
    have hu : onResidue F (d+1) x.val = (2:ℚ)^q • x.val := congrArg Subtype.val he
    have hh : Extends (plus q a b) (plus q b a) := by
      rw [plus_zero q hp,hx,map_smul,hu,smul_comm]
    have hz := extends_zero (h n a b hp hh)
    rw [hx,smul_eq_zero] at hz
    exact Subtype.ext (hz.resolve_left (by exact_mod_cast hk.ne'))
  intro h n a b hp hh
  let x : homology F d := ⟨_,matched_cycle (paired_matched hp)⟩
  have he : onHomology F d x = (2:ℚ)^q • x :=
    Subtype.ext ((plus_zero q hp).mp hh)
  exact (extends_iff (paired_matched hp)).mpr (congrArg Subtype.val (h x he))

def Remaining : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k → ∀ q, 2 ≤ q →
    Test (AlgebraicClosure k) q (2*q-1)

theorem all_iff : BeilinsonSoule ↔ Remaining := by
  rw [ConfigK.edge_iff]
  exact ⟨fun h k _ hk q hq => test_iff.mpr (h k hk q hq),
    fun h k _ hk q hq => test_iff.mp (h k hk q hq)⟩

#print axioms test_iff
#print axioms all_iff

end WeightProof.Horn
