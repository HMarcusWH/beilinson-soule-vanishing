import CoefficientObstruction

/-!
An equivalent test restricted to matched pairs with genuinely unbounded coefficient dimension.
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

theorem unbounded [IsAlgClosed F] {U : Subgroup (Single F n)} {a b : ListAt F n (d+1)}
    (ha : Vanishes Twin.Qbar q (d+1)) (h : Tracks U a b) (hf : Fails q ⟨n,a,b⟩) :
    ¬ Coefficients.Small U.subtype := by
  obtain ⟨x,hx⟩ := Copies.primitive_survivor h hf
  exact fun hs => hx (Coefficients.obstruction ha hs x.val)

def BoundedEntries (a b : ListAt F n (d+1)) : Prop :=
  ∃ U : Subgroup (Single F n), Tracks U a b ∧ Coefficients.Small U.subtype

def Expanded (a b : Disc F (d+1)) : Prop :=
  Relaxed a b ∨
    ∃ (k : ℕ) (u : Disc F (d+1)) (n : ℕ) (x y : ListAt F n (d+1)),
      0 < k ∧ row x = u * a^k ∧ row y = u * b^k ∧ BoundedEntries x y

theorem expanded_iff [IsAlgClosed F] {a b : Disc F (d+1)} (hd : 1 ≤ d) (hne : d+1 ≠ q)
    (ha : Vanishes Twin.Qbar q (d+1)) (h : Pure (letter a - letter b))
    (he : onResidue F (d+1) ((output F _).mkQ (letter a - letter b)) =
      (2:ℚ)^q • (output F _).mkQ (letter a - letter b)) :
    Expanded a b ↔ Possible a b := by
  refine ⟨?_,fun hp => Or.inl (relax hp)⟩
  rintro (hr | ⟨k,u,n,x,y,hk,hx,hy,U,ht,hb⟩)
  · exact (relaxed_iff hd hne h he).mp hr
  by_contra hf
  exact unbounded ha ht (survives_step h hf he hk hx hy) hb

def UnboundedTest (F : Type) [Field F] (q d : ℕ) : Prop :=
  ∀ (u : Pair F (d+1)), d+1 ≤ u.dim → Paired u.a u.b → ¬ BoundedEntries u.a u.b →
    Expanded (row (sieve u q (d+1)).a) (row (sieve u q (d+1)).b)

theorem unbounded_iff [IsAlgClosed F] (hd : 1 ≤ d) (hne : d+1 ≠ q)
    (ha : Vanishes Twin.Qbar q (d+1)) :
    UnboundedTest F q d ↔ Vanishes F q (d+1) := by
  rw [← large_iff ha]
  refine ⟨fun h u hn hp => ?_,fun h u hn hp _ => Or.inl (relax (h u hn hp))⟩
  by_contra hb
  have hc : Pure (chain u) := matched_pure (paired_matched hp)
  have he : ¬ BoundedEntries u.a u.b := by
    rintro ⟨U,ht,hU⟩
    exact unbounded ha ht hb hU
  exact hb ((expanded_iff hd hne ha (sieve_pure hc _ _) (sieve_eigen hp q)).mp (h u hn hp he))

#print axioms unbounded
#print axioms expanded_iff
#print axioms unbounded_iff

end WeightProof.Horn
