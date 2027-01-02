import HornRelax

/-!
For a pure cycle in a nontop weight, the weaker requirement is exact. Apply this to all projected pairs.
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

theorem relaxed_iff [Infinite F] {a b : Disc F (d+1)} (hd : 1 ≤ d) (hne : d+1 ≠ q)
    (h : Pure (letter a - letter b))
    (he : onResidue F (d+1) ((output F _).mkQ (letter a - letter b)) =
      (2:ℚ)^q • (output F _).mkQ (letter a - letter b)) :
    Relaxed a b ↔ Possible a b := by
  refine ⟨?_,relax⟩
  rintro ⟨k,u,n,x,y,U,hk,hx,hy,ht,hc⟩
  by_contra hf
  have hh := survives_step h hf he hk hx hy
  rcases hc with hv | ⟨L,_,hl⟩
  · exact tracks_free ht hd hv hh
  exact tracks_flag ht hne L hl hh

theorem sieve_eigen [Infinite F] {u : Pair F (d+1)} (h : Paired u.a u.b) (q : ℕ) :
    onResidue F (d+1) ((output F _).mkQ (chain (sieve u q (d+1)))) =
      (2:ℚ)^q • (output F _).mkQ (chain (sieve u q (d+1))) := by
  let x : homology F d := ⟨_,matched_cycle (paired_matched h)⟩
  obtain ⟨v,hv⟩ := (comparison F d).surjective x
  have he : (output F (d+1)).mkQ (chain u) = (comparison F d v).val :=
    congrArg Subtype.val hv.symm
  have hi := isolate_image (absolute_band (by omega) v) q
  rw [sieve_value,he,residue_isolate,map_smul,smul_comm ((2:ℚ)^q)]
  apply congrArg (fun z => denominator q (d+1) • z)
  have hy := comparison_adams (isolate (Integral.psi F (d+1)) q (d+1) v)
  rw [hi,map_smul] at hy
  exact congrArg Subtype.val hy.symm

def Routes (F : Type) [Field F] (q d : ℕ) : Prop :=
  ∀ (u : Pair F (d+1)), Paired u.a u.b →
    Relaxed (row (sieve u q (d+1)).a) (row (sieve u q (d+1)).b)

theorem routes_iff [Infinite F] (hd : 1 ≤ d) (hne : d+1 ≠ q) :
    Routes F q d ↔ Vanishes F q (d+1) := by
  rw [← universal_iff]
  refine ⟨fun h u hp => ?_,fun h u hp => relax (h u hp)⟩
  have hc : Pure (chain u) := matched_pure (paired_matched hp)
  exact (relaxed_iff hd hne (sieve_pure hc _ _) (sieve_eigen hp q)).mp (h u hp)

def WeakTest : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k → ∀ q, 2 ≤ q →
    Routes (AlgebraicClosure k) q (2*q-1)

theorem weak_iff : BeilinsonSoule ↔ WeakTest := by
  rw [projected_iff]
  exact ⟨fun h k _ hk q hq => (routes_iff (by omega) (by omega)).mpr
    (universal_iff.mp (h k hk q hq)),fun h k _ hk q hq => universal_iff.mpr
      ((routes_iff (by omega) (by omega)).mp (h k hk q hq))⟩

#print axioms relaxed_iff
#print axioms sieve_eigen
#print axioms routes_iff
#print axioms weak_iff

end WeightProof.Horn
