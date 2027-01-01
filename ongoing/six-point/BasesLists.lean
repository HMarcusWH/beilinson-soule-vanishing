import BasesMonoid

/-!
Labelled configurations from a list of representations of one group.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Bases

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


abbrev Disc (F : Type) [Field F] (d : ℕ) := Panel F (Fin (d+1))

def atFin (d : ℕ) (K : List G) (i : Fin (d+1)) := K[i.val]?.getD 1

def expose (d : ℕ) (K : List G) (a : Port F G) : Disc F d :=
  row (a.code ∘ atFin d K)

def display (d : ℕ) (L : List (Port F G)) (K : List G) := L.map (expose d K)

theorem atFin_map (d : ℕ) (K : List G) (u : G →* H) :
    atFin d (K.map u) = u ∘ atFin d K := by
  ext i
  rw [atFin,List.getElem?_map,Function.comp_apply,atFin]
  cases K[i.val]? <;> simp

theorem atFin_ofFn (x : Fin (d+1) → G) : atFin d (List.ofFn x) = x := by
  ext i
  unfold atFin
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]
  rfl

theorem atFin_back {K : List G} (h : K.length = d+1) : List.ofFn (atFin d K) = K := by
  apply List.ext_getElem (by simp [h])
  intro i hi hj
  rw [List.getElem_ofFn,atFin,List.getElem?_eq_getElem hj]
  rfl

theorem atFin_step (K : List G) (i : Fin (d+2)) :
    atFin d (K.eraseIdx i.val) = atFin (d+1) K ∘ i.succAbove := by
  ext j
  rw [atFin,Function.comp_apply,atFin,List.getElem?_eraseIdx]
  by_cases h : j.val < i.val
  · rw [ite_eq_left h,Fin.succAbove_of_castSucc_lt _ _ h]; rfl
  · rw [ite_eq_right h, Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]; rfl

theorem display_change (u : H →* G) (L : List (Port F G)) (K : List H) :
    display d L (K.map u) = display d (L.map (read u)) K := by
  simp only [display,List.map_map]
  apply congrArg (fun f => L.map f)
  ext a
  rw [expose,atFin_map]
  rfl

theorem display_cut (L : List (Port F G)) (K : List G) (i : Fin (d+2)) :
    display d L (K.eraseIdx i.val) = (display (d+1) L K).map (select F i.succAbove) := by
  simp only [display,List.map_map]
  apply congrArg (fun f => L.map f)
  ext a
  rw [expose,atFin_step]
  rfl

theorem display_copy (L : List (Port F G)) (K : List G) :
    display d (L.map copy) K = (display d L K).map (LinearBar.twice _) := by
  rw [display,display,List.map_map,List.map_map]
  rfl

#print axioms atFin_map
#print axioms atFin_ofFn
#print axioms atFin_back
#print axioms atFin_step
#print axioms display_change
#print axioms display_cut
#print axioms display_copy

end WeightProof.Bases
