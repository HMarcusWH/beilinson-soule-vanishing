import HornPolynomial
import FramePrimitive

/-!
Test all matched pairs without any prior Adams equation or filling.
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

def Universal (F : Type) [Field F] (q d : ℕ) : Prop :=
  ∀ (u : Pair F (d+1)), Paired u.a u.b →
    Possible (row (sieve u q (d+1)).a) (row (sieve u q (d+1)).b)

theorem of_vanish [Infinite F] (h : Vanishes F q (d+1)) : Universal F q d := by
  intro u hp
  have hc : Pure (chain u) := matched_pure (paired_matched hp)
  let x : homology F d := ⟨_,matched_cycle (paired_matched hp)⟩
  obtain ⟨v,hv⟩ := (comparison F d).surjective x
  have he : (output F (d+1)).mkQ (chain u) = (comparison F d v).val :=
    congrArg Subtype.val hv.symm
  have hy := vanish_on h (isolate_image (absolute_band (by omega) v) q)
  apply extends_possible
  apply zero_extends (sieve_pure hc _ _)
  change (output F (d+1)).mkQ (chain (sieve u q (d+1))) = 0
  rw [sieve_value,he,residue_isolate,hy,map_zero,ZeroMemClass.coe_zero,smul_zero]

theorem of_universal (h : Universal F q d) : Vanishes F q (d+1) := by
  apply weight_iff.mpr
  intro x he
  obtain ⟨k,n,a,b,hk,hp,hx⟩ := pair_class x
  let u : Pair F (d+1) := ⟨n,a,b⟩
  have hz : (output F (d+1)).mkQ (chain (sieve u q (d+1))) = 0 :=
    extends_zero (possible_extends (h u hp))
  have hv : onResidue F (d+1) x.val = (2:ℚ)^q • x.val := congrArg Subtype.val he
  change (output F (d+1)).mkQ (chain u) = _ at hx
  rw [sieve_value,hx,map_smul,isolate_fixed hv,smul_eq_zero] at hz
  have hh := hz.resolve_left (denominator_nonzero _ _)
  exact Subtype.ext ((smul_eq_zero.mp hh).resolve_left (by exact_mod_cast hk.ne'))

theorem universal_iff [Infinite F] : Universal F q d ↔ Vanishes F q (d+1) :=
  ⟨of_universal,of_vanish⟩

def Projected : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k → ∀ q, 2 ≤ q →
    Universal (AlgebraicClosure k) q (2*q-1)

theorem projected_iff : BeilinsonSoule ↔ Projected := by
  rw [ConfigK.edge_iff]
  simp only [Edge,Projected,universal_iff,weight_iff]

#print axioms of_vanish
#print axioms of_universal
#print axioms universal_iff
#print axioms projected_iff

end WeightProof.Horn
