import HornReverse

/-!
Finite transport after a common enlargement is both necessary and sufficient.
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

theorem extends_possible {a b : Disc F (d+1)} (h : Extends a b) : Possible a b := by
  obtain ⟨k,u,s,t,hk,ha,hs,ht⟩ := h
  obtain ⟨n,x,y,rfl,rfl,hp⟩ := along_rank s t ha
  exact ⟨k,u,n,_,_,hk,(end_row x).symm.trans hs,(end_row y).symm.trans ht,along_moves hp⟩

theorem finite_iff (a b : Disc F (d+1)) : Possible a b ↔ Extends a b :=
  ⟨possible_extends,extends_possible⟩

theorem possible_iff {a b : Disc F (d+1)} (h : Matched a b) :
    Possible a b ↔ (output F (d+1)).mkQ (letter a - letter b) = 0 :=
  (finite_iff a b).trans (extends_iff h)

def Descent (F : Type) [Field F] (q d : ℕ) : Prop :=
  ∀ (n : ℕ) (a b : ListAt F n (d+1)), Paired a b →
    Possible (plus q a b) (plus q b a) → Possible (row a) (row b)

theorem descent_iff : Descent F q d ↔ Vanishes F q (d+1) := by
  rw [weight_iff,← test_iff]
  simp only [Descent,Test,finite_iff]

def FiniteTest : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k → ∀ q, 2 ≤ q →
    Descent (AlgebraicClosure k) q (2*q-1)

theorem criterion : BeilinsonSoule ↔ FiniteTest := by
  rw [all_iff]
  simp only [Remaining,FiniteTest,Descent,Test,finite_iff]

#print axioms extends_possible
#print axioms finite_iff
#print axioms possible_iff
#print axioms descent_iff
#print axioms criterion

end WeightProof.Horn
