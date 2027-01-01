import HornEquivalence

/-!
One extra vertex and simultaneous changes of basis on every facet.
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

def top (a : ListAt F n (d+1)) (v : Single F n) : ListAt F n (d+2) :=
  Fin.lastCases (motive := fun _ => Single F n) v a

theorem top_end (a : ListAt F n (d+1)) (v : Single F n) :
    endFace F (d+1) (row (top a v)) = row a := by
  rw [endFace,side,select_row,Fin.succAbove_last]
  simp [Function.comp_def,top]

theorem past (i : Fin (d+2)) (j : Fin (d+1)) :
    i.castSucc.succAbove j.castSucc = (i.succAbove j).castSucc := by
  apply Fin.ext
  simp only [step_val,Fin.val_castSucc]

theorem final_vertex (i : Fin (d+2)) :
    i.castSucc.succAbove (Fin.last (d+1)) = Fin.last (d+2) := by
  apply Fin.ext
  simp only [step_val,Fin.val_castSucc,Fin.val_last]
  split <;> omega

def Carries (a b : ListAt F n (d+1)) (i : Fin (d+2)) (g : Single F n) : Prop :=
  ∀ j : Fin (d+1), ∃ t ∈ signs F n, a (i.succAbove j) * g = t * b (i.succAbove j)

theorem top_match {a b : ListAt F n (d+1)} {g : Single F n} {i : Fin (d+2)}
    (h : Carries a b i g) (v : Single F n) :
    side F i.castSucc (row (top a v)) = side F i.castSucc (row (top b (v*g))) := by
  apply row_related
  refine ⟨g,fun j => ?_⟩
  cases j using Fin.lastCases with
  | last =>
    refine ⟨1,Subgroup.one_mem _,?_⟩
    simp [top]
  | cast j =>
    simp only [Function.comp_apply,past,top,Fin.lastCases_castSucc]
    exact h j

def FiniteMoves (a b : ListAt F n (d+1)) : Prop :=
  ∃ (G : Type) (_g : Group G) (_f : Fintype G) (f : G →* Single F n) (v : Single F n),
    ∀ i, ∃ t, Carries a b i (f t * v)

#print axioms top_end
#print axioms past
#print axioms final_vertex
#print axioms top_match

end WeightProof.Horn
