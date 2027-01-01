import ConfigSign
import PolarAdams

/-!
Cancellation of all cross terms before passing to homology.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.ConfigK

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open PolyRep

def written (u : I → G) (f : G →* Single F n) := letter (row (f ∘ u))

theorem written_perm (u : I → G) {f : G →* Single F n} {g : G →* Single F m}
    (h : Permuted f g) : written u f = written u g := by
  rw [written,written,row_perm h]

theorem written_join (u : I → G) (f : G →* Single F n) (g : G →* Single F m) :
    written u (join f g) = written u f + written u g := by
  rw [written,written,written,← letter_mul,Bases.row_mul]
  rfl

theorem written_tensor (u : I → G) (f : G →* Single F n) (g : G →* Single F m)
    (h : G →* Single F k) :
    written u (tens (join f g) h) = written u (tens f h) + written u (tens g h) :=
  (written_perm u (perm_tens_join f g h)).symm.trans (written_join ..)

theorem written_right (u : I → G) (f : G →* Single F n) (g : G →* Single F m)
    (h : G →* Single F k) :
    written u (tens f (join g h)) = written u (tens f g) + written u (tens f h) := by
  rw [written_perm u (perm_tens_swap f _),written_tensor,
    written_perm u (perm_tens_swap g _),written_perm u (perm_tens_swap h _)]

def formula (u : I → G) (f : G →* Single F n) : Words (Panel F I) :=
  written u (tens f f) - (2 : ℚ) • written u (exterior f)

theorem formula_join (u : I → G) (f : G →* Single F n) (g : G →* Single F m) :
    formula u (join f g) = formula u f + formula u g := by
  rw [formula,formula,formula,written_tensor,written_right,written_right,
    written_perm u (perm_tens_swap g f),← written_perm u (perm_wedge_join f g),
    written_join,written_join]
  module

def squareRow (a : I → Single F n) : Words (Panel F I) :=
  letter (row ((tensor n).gl F ∘ a)) - (2 : ℚ) • letter (row ((wedge n).gl F ∘ a))

theorem square_comp (u : I → G) (f : G →* Single F n) :
    squareRow (f ∘ u) = formula u f := by
  rw [squareRow,← tens_id]
  rfl

theorem square_block (a : I → Single F n) (b : I → Single F m) :
    squareRow (Bases.block a b) = squareRow a + squareRow b := by
  let u := fun i => (a i,b i)
  let f := MonoidHom.fst (Single F n) (Single F m)
  let g := MonoidHom.snd (Single F n) (Single F m)
  change squareRow (join f g ∘ u) = squareRow (f ∘ u) + squareRow (g ∘ u)
  rw [square_comp,square_comp,square_comp,formula_join]

#print axioms written_perm
#print axioms written_join
#print axioms written_tensor
#print axioms written_right
#print axioms formula_join
#print axioms square_comp
#print axioms square_block

end WeightProof.ConfigK
