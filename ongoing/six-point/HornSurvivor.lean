import HornSubgroup
import PolarBuild

/-!
A nonzero projected pair forces a class at every finite index in every compatible subgroup.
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

def Fails (q : ℕ) (u : Pair F (d+1)) : Prop :=
  ¬ Possible (row (sieve u q (d+1)).a) (row (sieve u q (d+1)).b)

variable {U : Subgroup (Single F n)} {a b : ListAt F n (d+1)}

theorem tracks_detect [Infinite F] (h : Tracks U a b) (hf : Fails q ⟨n,a,b⟩) :
    Detected (testSpace (⊥ : Submodule ℚ (Weight F (d+1) q)) n) U
      (d+1) (2 * volume F n (d+1)) := by
  obtain ⟨z,hz,he⟩ := tracks_class h
  refine ⟨z.val,z.property,?_,hz⟩
  intro hm
  have ha : detect q U.subtype (cl _ z) = 0 := (test_push U.subtype z.property).mp hm
  have hi := (pick_iff (absolute_band (by omega) _)).mp ha
  have eq := subdivide U (cl _ z) he q
  rw [hi,map_zero,ZeroMemClass.coe_zero,smul_zero,smul_eq_zero] at eq
  have hk : (volume F n (d+1) : ℚ) ≠ 0 := by exact_mod_cast (volume_pos F n (d+1)).ne'
  apply hf
  apply extends_possible
  exact zero_extends (sieve_pure (u := ⟨n,a,b⟩)
    (matched_pure (paired_matched (tracks_paired h))) _ _) (eq.resolve_left hk)

theorem covered_detect [Infinite F] (h : Tracks U a b) (hf : Fails q ⟨n,a,b⟩)
    (L : Subgroup U) [L.FiniteIndex] :
    ∃ t : Slat.Cycle L (d+1), detect q (U.subtype.comp L.subtype) (cl _ t) ≠ 0 ∧
      t.val.support.card ≤ Nat.card (U ⧸ L) * (2 * volume F n (d+1)) := by
  obtain ⟨x,hx,he,hb⟩ := detected_cover (tracks_detect h hf) L
  exact ⟨⟨x,hx⟩,he,hb⟩

theorem tracks_built [Infinite F] (h : Tracks U a b) (hs : NoSplit F (d+1) q)
    (L : Subgroup U) [L.FiniteIndex] (hb : Built L F q (U.subtype.comp L.subtype)) :
    ¬ Fails q ⟨n,a,b⟩ := by
  intro hf
  obtain ⟨t,he,_⟩ := covered_detect h hf L
  exact he (built_zero (by omega) hs _ hb)

theorem tracks_free [Infinite F] (h : Tracks U a b) (hd : 1 ≤ d) (hu : VirtuallyFree U) :
    ¬ Fails q ⟨n,a,b⟩ :=
  fun hf => detect_not_virtual (by omega) (test_boundary _ _) (tracks_detect h hf) hu

#print axioms tracks_detect
#print axioms covered_detect
#print axioms tracks_built
#print axioms tracks_free

end WeightProof.Horn
