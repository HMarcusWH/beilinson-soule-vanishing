import SheetBuilt

/-!
The new target allows construction out of rank below the degree on either side of the projected test.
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

/-- A common translation class with all face changes in a group built from small representations. -/
def Constructed (a b : ListAt F n (d+1)) : Prop :=
  ∃ U : Subgroup (Single F n), Tracks U a b ∧ Cofactor.Faces U (d+1) ∧
    Built U F (d+1) U.subtype

def Easier (a b : Disc F (d+1)) : Prop :=
  Relaxed a b ∨
    ∃ (k : ℕ) (u : Disc F (d+1)) (n : ℕ) (x y : ListAt F n (d+1)),
      0 < k ∧ row x = u * a^k ∧ row y = u * b^k ∧ Constructed x y

theorem easier_iff [IsAlgClosed F] {a b : Disc F (d+1)} (hd : 1 ≤ d) (hne : d+1 ≠ q)
    (ha : Vanishes Twin.Qbar q (d+1)) (h : Pure (letter a - letter b))
    (he : onResidue F (d+1) ((output F _).mkQ (letter a - letter b)) =
      (2:ℚ)^q • (output F _).mkQ (letter a - letter b)) :
    Easier a b ↔ Possible a b := by
  refine ⟨?_,fun hp => Or.inl (relax hp)⟩
  rintro (hr | ⟨k,u,n,x,y,hk,hx,hy,U,ht,hu,hb⟩)
  · exact (relaxed_iff hd hne h he).mp hr
  by_contra hf
  exact Copies.cannot_build ha ht hu (survives_step h hf he hk hx hy) hb

def Reduced (F : Type) [Field F] (q d : ℕ) : Prop :=
  ∀ (u : Pair F (d+1)), d+1 ≤ u.dim → Paired u.a u.b → ¬ Constructed u.a u.b →
    Easier (row (sieve u q (d+1)).a) (row (sieve u q (d+1)).b)

theorem reduced_iff [IsAlgClosed F] (hd : 1 ≤ d) (hne : d+1 ≠ q)
    (ha : Vanishes Twin.Qbar q (d+1)) :
    Reduced F q d ↔ Vanishes F q (d+1) := by
  rw [← large_iff ha]
  refine ⟨fun h u hn hp => ?_,fun h u hn hp _ => Or.inl (relax (h u hn hp))⟩
  by_contra hb
  have hc : Pure (chain u) := matched_pure (paired_matched hp)
  have he : ¬ Constructed u.a u.b := by
    rintro ⟨U,ht,hu,hU⟩
    exact Copies.cannot_build ha ht hu hb hU
  exact hb ((easier_iff hd hne ha (sieve_pure hc _ _) (sieve_eigen hp q)).mp (h u hn hp he))

#print axioms easier_iff
#print axioms reduced_iff

end WeightProof.Horn
