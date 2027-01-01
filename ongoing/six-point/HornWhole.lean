import HornAllFaces

/-!
Rank equal to the homological degree is excluded as well. In positive characteristic a finite group works on the original lists.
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

variable {a b : ListAt F n (d+1)} {u : Fin (d+2) → Single F n}

theorem finite_at_degree (hd : 1 ≤ d) (hu : ∀ i, Carries a b i (u i))
    (hm : m ≤ d+1) (hf : ringChar F ≠ 0) (f : normalized u →* Single F m) :
    Finite f.range := by
  let : NeZero (ringChar F) := ⟨hf⟩
  let : Algebra (ZMod (ringChar F)) F :=
    (ZMod.castHom (dvd_refl (ringChar F)) F).toAlgebra
  let : Fact (ringChar F).Prime := ⟨(CharP.char_is_prime_or_zero F _).resolve_right hf⟩
  exact Cofactor.finite_ring (Cofactor.double_model (ZMod (ringChar F))
    (all_faces hu) (by omega) (by omega) f)

theorem group_finite (hd : 1 ≤ d) (hu : ∀ i, Carries a b i (u i))
    (hn : n ≤ d+1) (hf : ringChar F ≠ 0) : Finite (normalized u) := by
  let U := normalized u
  let : Finite U.subtype.range := finite_at_degree hd hu hn hf U.subtype
  exact Finite.of_injective (fun x : U => (⟨x.val,x,rfl⟩ : U.subtype.range))
    (fun _ _ h => Subtype.ext (congrArg (fun y : U.subtype.range => y.val) h))

theorem whole_moves (hd : 1 ≤ d) (h : Paired a b) (hf : ringChar F ≠ 0) (hn : n ≤ d+1) :
    FiniteMoves a b := by
  choose u hu using h
  have hw : ∀ i, Carries a b i (u i) := hu
  let : Finite (normalized u) :=
    group_finite hd hw hn hf
  let : Fintype (normalized u) := Fintype.ofFinite _
  obtain ⟨v,hv⟩ := tracks_normalized hw
  refine ⟨normalized u,inferInstance,inferInstance,(normalized u).subtype,v,fun i => ?_⟩
  obtain ⟨t,ht,he⟩ := hv i
  exact ⟨⟨t,ht⟩,he⟩

theorem whole_possible (hd : 1 ≤ d) (h : Paired a b) (hf : ringChar F ≠ 0) (hn : n ≤ d+1) :
    Possible (row a) (row b) := by
  refine ⟨1,1,n,a,b,by decide,?_,?_,whole_moves hd h hf hn⟩ <;> simp

theorem whole_zero (hd : 1 ≤ d) (h : Paired a b) (hf : ringChar F ≠ 0) (hn : n ≤ d+1) :
    (output F (d+1)).mkQ (letter (row a) - letter (row b)) = 0 :=
  (possible_iff (paired_matched h)).mp (whole_possible hd h hf hn)

theorem whole_rank (hd : 1 ≤ d) (h : Paired a b) (hf : ringChar F ≠ 0) (hb : Fails q ⟨n,a,b⟩) :
    d+2 ≤ n := by
  by_contra! hn
  apply hb
  let u : Pair F (d+1) := ⟨n,a,b⟩
  have hc : Pure (chain u) := matched_pure (paired_matched h)
  have he : (output F (d+1)).mkQ (chain u) = 0 := whole_zero hd h hf (show n ≤ d+1 by omega)
  apply extends_possible
  apply zero_extends (sieve_pure hc _ _)
  change (output F (d+1)).mkQ (chain (sieve u q (d+1))) = 0
  rw [sieve_value,he,map_zero,smul_zero]

#print axioms finite_at_degree
#print axioms group_finite
#print axioms whole_moves
#print axioms whole_possible
#print axioms whole_zero
#print axioms whole_rank

end WeightProof.Horn
