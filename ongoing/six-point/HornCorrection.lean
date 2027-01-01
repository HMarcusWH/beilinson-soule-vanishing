import HornExchange

/-!
The exact correction formula includes the face of the original boundary.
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

theorem correction (i : Fin (d+2)) (e : Fin (d+1))
    (hi : i = e.castSucc ∨ i = Fin.last (d+1))
    {x : Chains F (d+1)} (h : Ready i.val x) :
    down F (d+1) (duplicate F i x) + duplicate F e (down F d x) =
      (-1:ℚ)^i.val • duplicate F e (erase F i x) := by
  rw [down_eq,Fin.sum_univ_succAbove _ i.castSucc,erase_left,down_eq,map_sum,add_assoc,
    ← Finset.sum_add_distrib,Finset.sum_eq_single i]
  · have hs : i.castSucc.succAbove i = i.succ :=
      Fin.succAbove_of_le_castSucc _ _ le_rfl
    rw [hs,erase_right,Fin.val_castSucc,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,map_smul]
    abel
  · intro j _ hn
    rcases hn.lt_or_gt with hj|hj
    · rw [Fin.succAbove_castSucc_of_lt _ _ hj,erase_early hj,h j hj,map_zero,
        smul_zero,smul_zero,map_zero,add_zero]
    · rcases hi with rfl|rfl
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hj.le),
          erase_late hj,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,map_smul,neg_add_cancel]
      · exact (not_lt.mpr (Fin.le_last j) hj).elim
  · simp

theorem duplicate_pure (i : Fin (d+2)) {x : Chains F (d+1)} (h : Pure x) :
    down F (d+1) (duplicate F i x) = 0 := by
  obtain ⟨e,he⟩ : ∃ e : Fin (d+1), i = e.castSucc ∨ i = Fin.last (d+1) := by
    cases i using Fin.lastCases with
    | last => exact ⟨0,Or.inr rfl⟩
    | cast j => exact ⟨j,Or.inl rfl⟩
  have a := correction i e he (x := x) (fun j _ => h j)
  rwa [down_pure h,map_zero,add_zero,h i,map_zero,smul_zero] at a

def improve (i : Fin (d+1)) (x : Chains F (d+1)) : Chains F (d+1) :=
  x - duplicate F i (erase F i.castSucc x)

theorem improve_ready (i : Fin (d+1)) {x : Chains F (d+1)} (h : Ready i.val x) :
    Ready (i.val+1) (improve i x) := by
  intro j hj
  rw [improve,map_sub]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with ht|ht
  · cases d with
    | zero => omega
    | succ d =>
    let k : Fin (d+2) := ⟨j.val,lt_trans ht i.isLt⟩
    have hh : k.castSucc = j := Fin.ext rfl
    rw [← hh,erase_early (show k < i from ht),h k.castSucc ht]
    have he : erase F k (erase F i.castSucc x) = 0 := by
      have ha : i.castSucc.succAbove ∘ k.succAbove = k.castSucc.succAbove ∘
          (i.pred (by exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le k) (show k < i from ht)))).castSucc.succAbove := by
        funext a
        apply Fin.ext
        have hm : k.val < i.val := ht
        simp only [Function.comp_apply,step_val,Fin.val_castSucc,Fin.val_pred]
        split_ifs <;> omega
      rw [erase,erase,index_comp,ha,← index_comp]
      change index F _ (erase F k.castSucc x) = _
      rw [h k.castSucc ht,map_zero]
    rw [he,map_zero,sub_zero]
  · rw [show j = i.castSucc from Fin.ext ht,erase_left,sub_self]

#print axioms correction
#print axioms duplicate_pure
#print axioms improve_ready

end WeightProof.Horn
