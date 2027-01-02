import HornPair

/-!
Represent the entire Adams equation by a second pair of finite configurations.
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

open PolyRep

def plus (q : ℕ) (a b : ListAt F n d) : Disc F d :=
  row ((tensor n).gl F ∘ a) * row ((wedge n).gl F ∘ b)^2 * row b^(2^q)

theorem plus_value (q : ℕ) (a b : ListAt F n d) :
    letter (plus q a b) - letter (plus q b a) =
      operation F d (letter (row a) - letter (row b)) -
      (2:ℚ)^q • (letter (row a) - letter (row b)) := by
  simp only [plus,letter_mul,letter_pow,Nat.cast_ofNat,Nat.cast_pow,
    operation,map_sub,adams_letter,squareRow]
  module

theorem plus_pure (q : ℕ) {a b : ListAt F n (d+1)} (h : Paired a b) :
    Pure (letter (plus q a b) - letter (plus q b a)) := by
  rw [plus_value]
  have hp := matched_pure (paired_matched h)
  intro j
  rw [map_sub,map_smul,hp j,smul_zero,sub_zero]
  exact (adams_select _ _).symm.trans (by
    change adams F (Fin (d+1)) (erase F j _) = _
    rw [hp j,map_zero])

theorem plus_zero (q : ℕ) {a b : ListAt F n (d+1)} (h : Paired a b) :
    Extends (plus q a b) (plus q b a) ↔
      onResidue F (d+1) ((output F (d+1)).mkQ (letter (row a) - letter (row b))) =
        (2:ℚ)^q • (output F (d+1)).mkQ (letter (row a) - letter (row b)) := by
  rw [← sub_eq_zero,onResidue_mk,← map_smul,← map_sub,← plus_value]
  exact ⟨extends_zero,zero_extends (plus_pure q h)⟩

#print axioms plus_value
#print axioms plus_pure
#print axioms plus_zero

end WeightProof.Horn
