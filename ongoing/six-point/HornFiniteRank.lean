import HornColours

/-!
No matched pair below the degree can survive in positive characteristic. No lower-weight hypothesis is used.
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

variable {a b : ListAt F n (d+1)}

theorem small_image {u : Fin (d+2) → Single F n} (hu : ∀ i, Carries a b i (u i))
    (hf : ringChar F ≠ 0) (hm : m < d+1) (f : normalized u →* Single F m) :
    Finite f.range := Cofactor.finite_image (normalized_faces hu) hm f hf

theorem small_integer_model {u : Fin (d+2) → Single F n} (hu : ∀ i, Carries a b i (u i))
    (hm : m < d+1) (f : normalized u →* Single F m) :
    Cofactor.Model ℤ f := Cofactor.integer_model (normalized_faces hu) hm f

theorem small_moves (h : Paired a b) (hf : ringChar F ≠ 0) (hn : n < d+1) :
    FiniteMoves a b := by
  choose u hu using h
  have hw : ∀ i, Carries a b i (u i) := hu
  let : Finite (normalized u) :=
    Cofactor.finite_group (normalized_faces hw) hn hf
  let : Fintype (normalized u) := Fintype.ofFinite _
  obtain ⟨v,hv⟩ := tracks_normalized hw
  refine ⟨normalized u,inferInstance,inferInstance,(normalized u).subtype,v,fun i => ?_⟩
  obtain ⟨t,ht,he⟩ := hv i
  exact ⟨⟨t,ht⟩,he⟩

theorem small_possible (h : Paired a b) (hf : ringChar F ≠ 0) (hn : n < d+1) :
    Possible (row a) (row b) := by
  refine ⟨1,1,n,a,b,by decide,?_,?_,small_moves h hf hn⟩ <;> simp

theorem small_zero (h : Paired a b) (hf : ringChar F ≠ 0) (hn : n < d+1) :
    (output F (d+1)).mkQ (letter (row a) - letter (row b)) = 0 :=
  (possible_iff (paired_matched h)).mp (small_possible h hf hn)

theorem large_pair (h : Paired a b) (hf : ringChar F ≠ 0) (hb : Fails q ⟨n,a,b⟩) :
    d+1 ≤ n := by
  by_contra! hn
  apply hb
  let u : Pair F (d+1) := ⟨n,a,b⟩
  have hc : Pure (chain u) := matched_pure (paired_matched h)
  have he : (output F (d+1)).mkQ (chain u) = 0 := small_zero h hf hn
  apply extends_possible
  apply zero_extends (sieve_pure hc _ _)
  change (output F (d+1)).mkQ (chain (sieve u q (d+1))) = 0
  rw [sieve_value,he,map_zero,smul_zero]

#print axioms small_image
#print axioms small_integer_model
#print axioms small_moves
#print axioms small_possible
#print axioms small_zero
#print axioms large_pair

end WeightProof.Horn
