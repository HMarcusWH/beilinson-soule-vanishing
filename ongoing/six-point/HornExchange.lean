import HornIndex

/-!
Duplicating an adjacent vertex preserves all earlier zero faces.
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

theorem erase_early {i j : Fin (d+2)} (h : j < i) (x : Chains F (d+1)) :
    erase F j.castSucc (duplicate F i x) =
      duplicate F (i.pred (by exact (ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) h)))) (erase F j x) := by
  let hi : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) h)
  have he : i.predAbove ∘ j.castSucc.succAbove = j.succAbove ∘ (i.pred hi).predAbove := by
    funext k
    apply Fin.ext
    have hh : j.val < i.val := h
    simp only [Function.comp_apply,fold_val,step_val,Fin.val_castSucc,Fin.val_pred]
    split_ifs <;> omega
  rw [erase,duplicate,duplicate,erase,index_comp,index_comp,he]

theorem erase_late {i : Fin (d+1)} {j : Fin (d+2)} (h : i.castSucc < j) (x : Chains F (d+1)) :
    erase F j.succ (duplicate F i.castSucc x) = duplicate F i (erase F j x) := by
  have he : i.castSucc.predAbove ∘ j.succ.succAbove = j.succAbove ∘ i.predAbove := by
    funext k
    apply Fin.ext
    have hh : i.val < j.val := h
    simp only [Function.comp_apply,fold_val,step_val,Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> omega
  rw [erase,duplicate,duplicate,erase,index_comp,index_comp,he]

def Ready (r : ℕ) (x : Chains F (d+1)) : Prop :=
  ∀ j : Fin (d+2), j.val < r → erase F j x = 0

def Pure (x : Chains F (d+1)) : Prop := ∀ j, erase F j x = 0

theorem down_pure {x : Chains F (d+1)} (h : Pure x) : down F d x = 0 := by
  rw [down_eq]
  exact Finset.sum_eq_zero fun j _ => by rw [h j,smul_zero]

theorem ready_end {x : Chains F (d+1)} (h : Ready (d+1) x) :
    down F d x = (-1:ℚ)^(d+1) • erase F (Fin.last (d+1)) x := by
  rw [down_eq,Finset.sum_eq_single (Fin.last (d+1))]
  · rfl
  · intro j _ hj
    have ht := Fin.lt_last_iff_ne_last.mpr hj
    rw [h j ht,smul_zero]
  · simp

#print axioms erase_early
#print axioms erase_late
#print axioms down_pure
#print axioms ready_end

end WeightProof.Horn
