import ConfigK

/-!
Reindexing the signed-basis complex by arbitrary maps of the vertex sets.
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

def index (F : Type) [Field F] (u : Fin (m+1) → Fin (n+1)) :
    Chains F n →ₗ[ℚ] Chains F m := transport (select F u)

theorem index_comp (u : Fin (m+1) → Fin (n+1)) (v : Fin (k+1) → Fin (m+1)) (x : Chains F n) :
    index F v (index F u x) = index F (u ∘ v) x := by
  suffices hh : (index F v).comp (index F u) = index F (u ∘ v) from DFunLike.congr_fun hh x
  apply words_ext
  intro t
  obtain ⟨_,a,rfl⟩ := row_exists t
  rw [LinearMap.comp_apply,index,index,index,transport_letter,transport_letter,transport_letter]
  rfl

theorem index_id (x : Chains F n) : index F (id : Fin (n+1) → Fin (n+1)) x = x := by
  suffices hh : index F (id : Fin (n+1) → Fin (n+1)) = LinearMap.id from DFunLike.congr_fun hh x
  apply words_ext
  intro t
  obtain ⟨_,a,rfl⟩ := row_exists t
  rw [index,transport_letter]
  rfl

def erase (F : Type) [Field F] (i : Fin (d+2)) :
    Chains F (d+1) →ₗ[ℚ] Chains F d := index F i.succAbove

def duplicate (F : Type) [Field F] (i : Fin (d+1)) :
    Chains F d →ₗ[ℚ] Chains F (d+1) := index F i.predAbove

theorem down_eq (x : Chains F (d+1)) :
    down F d x = ∑ i : Fin (d+2), (-1:ℚ)^i.val • erase F i x := by
  simp only [down,erase,index,LinearMap.sum_apply,LinearMap.smul_apply]

theorem erase_left (i : Fin (d+1)) (x : Chains F d) :
    erase F i.castSucc (duplicate F i x) = x := by
  rw [erase,duplicate,index_comp,show i.predAbove ∘ i.castSucc.succAbove = id from
    funext (Fin.predAbove_succAbove i),index_id]

theorem step_val (i : Fin (d+1)) (j : Fin d) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  by_cases h : j.val < i.val
  · rw [ite_eq_left h,Fin.succAbove_of_castSucc_lt _ _ (by exact h)];rfl
  · rw [ite_eq_right h,Fin.succAbove_of_le_castSucc _ _ (by exact le_of_not_gt h)];rfl

theorem fold_val (i : Fin d) (j : Fin (d+1)) :
    (i.predAbove j).val = if j.val ≤ i.val then j.val else j.val - 1 := by
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h,Fin.predAbove_of_le_castSucc _ _ (by exact h)];rfl
  · rw [ite_eq_right h,Fin.predAbove_of_castSucc_lt _ _ (by exact lt_of_not_ge h)];rfl

theorem erase_right (i : Fin (d+1)) (x : Chains F d) :
    erase F i.succ (duplicate F i x) = x := by
  have he : i.predAbove ∘ i.succ.succAbove = id := by
    funext j
    apply Fin.ext
    rw [Function.comp_apply,fold_val,step_val,Fin.val_succ,id_eq]
    split_ifs <;> omega
  rw [erase,duplicate,index_comp,he,index_id]

#print axioms index_comp
#print axioms index_id
#print axioms down_eq
#print axioms erase_left
#print axioms step_val
#print axioms fold_val
#print axioms erase_right

end WeightProof.Horn
