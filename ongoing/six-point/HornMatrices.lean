import HornCriterion
import NewtonCopies

/-!
Lift each factor of the Adams polynomial by an explicit pair of block matrices.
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

open PolyRep WeightProof.Newton

theorem row_copies (a : ListAt F n d) (k : ℕ) :
    row (repeatGL F n k ∘ a) = row a ^ k := by
  rw [repeatGL]
  induction k with
  | zero =>
    rw [copies,pow_zero]
    exact row_trivial (n*0)
  | succ k ih =>
    rw [copies,pow_succ,← ih,Bases.row_mul]
    rfl

abbrev width (i n : ℕ) := n*n + wedgeRank n*2 + n*(2^i)

def blockStep (i : ℕ) (a b : ListAt F n d) : ListAt F (width i n) d :=
  Bases.block (Bases.block ((tensor n).gl F ∘ a)
    (repeatGL F (wedgeRank n) 2 ∘ ((wedge n).gl F ∘ b))) (repeatGL F n (2^i) ∘ b)

theorem blockStep_row (i : ℕ) (a b : ListAt F n d) : row (blockStep i a b) = plus i a b := by
  rw [blockStep,← Bases.row_mul,← Bases.row_mul,row_copies,row_copies]
  rfl

structure Pair (F : Type) [Field F] (d : ℕ) where
  dim : ℕ
  a : ListAt F dim d
  b : ListAt F dim d

def liftPair (i : ℕ) (u : Pair F d) : Pair F d :=
  ⟨width i u.dim,blockStep i u.a u.b,blockStep i u.b u.a⟩

def chain (u : Pair F d) : Chains F d := letter (row u.a) - letter (row u.b)

theorem chain_step (i : ℕ) (u : Pair F d) :
    chain (liftPair i u) = operation F d (chain u) - (2:ℚ)^i • chain u := by
  simp only [chain,liftPair,blockStep_row,plus_value]

theorem pure_step (i : ℕ) {u : Pair F (d+1)} (h : Pure (chain u)) :
    Pure (chain (liftPair i u)) := by
  intro j
  rw [chain_step,map_sub,map_smul,h j,smul_zero,sub_zero]
  exact (adams_select _ _).symm.trans (by
    change adams F (Fin (d+1)) (erase F j _) = _
    rw [h j,map_zero])

#print axioms row_copies
#print axioms blockStep_row
#print axioms chain_step
#print axioms pure_step

end WeightProof.Horn
