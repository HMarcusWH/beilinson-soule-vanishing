import RatioSupport

/-!
The number of active tensor factors in one minimal relation, via multiplication of evaluation spaces.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Segre

/- In a minimal zero relation no nonconstant function stabilizes the space of evaluations. -/
section
variable {K I : Type} [Fintype K] [Fintype I] [DecidableEq I] {C : Submodule ℚ (K → ℚ)}
    {A : I → Submodule ℚ (K → ℚ)} {w u : K → ℚ} {S : Finset I}


def Minimal (w : K → ℚ) (C : Submodule ℚ (K → ℚ)) : Prop :=
  (∀ f ∈ C, ∑ k, w k * f k = 0) ∧
  ∀ R : Finset K, R.Nonempty → R ≠ Finset.univ → ∃ f ∈ C, ∑ k ∈ R, w k * f k ≠ 0

def Stabilizes (u : K → ℚ) (C : Submodule ℚ (K → ℚ)) : Prop :=
  ∀ f ∈ C, u * f ∈ C

omit [Fintype K] in
theorem restrict_level (hu : Stabilizes u C) (T : Finset ℚ)
    (f : K → ℚ) (hf : f ∈ C) :
    (fun k => (∏ b ∈ T, (u k-b)) * f k) ∈ C := by
  induction T using Finset.induction_on with
  | empty => simpa
  | @insert b T hb ih =>
    let g : K → ℚ := fun k => (∏ c ∈ T, (u k-c)) * f k
    have hh := C.sub_mem (hu g ih) (C.smul_mem b ih)
    have he : (fun k => (∏ c ∈ insert b T, (u k-c)) * f k) = u*g - b • g := by
      ext k
      simp only [Finset.prod_insert hb,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,g]
      ring
    rwa [he]

theorem constant (h : Minimal w C) (hu : Stabilizes u C) (i j : K) : u i = u j := by
  by_contra hn
  let R := Finset.univ.filter (fun k => u k = u i)
  have he : R ≠ Finset.univ := by
    intro e
    have hh : j ∈ R := e.symm ▸ Finset.mem_univ j
    exact hn (Finset.mem_filter.mp hh).2.symm
  obtain ⟨f,hf,hne⟩ := h.2 R ⟨i,by simp [R]⟩ he
  let T := (Finset.univ.image u).erase (u i)
  let a := ∏ b ∈ T, (u i-b)
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun b hb =>
    sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hb).1))
  have hr : (fun k => if u k = u i then a*f k else 0) ∈ C := by
    have hh := restrict_level hu T f hf
    · convert hh using 1
      ext k
      by_cases hk : u k = u i
      · simp [hk,a]
      · have ht : u k ∈ T := Finset.mem_erase.mpr ⟨hk,Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
        rw [ite_eq_right hk,Finset.prod_eq_zero ht (by simp),zero_mul]
  apply mul_ne_zero ha hne
  unfold R
  rw [Finset.mul_sum,Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl ?_) (h.1 _ hr)
  intro k _
  by_cases hk : u k = u i <;> simp [hk,mul_left_comm]

end

/- Every nonconstant factor strictly increases the dimension of any preceding product. The proof uses pointwise products of function spaces. -/
section
variable {K I : Type} [Fintype K] [Fintype I] [DecidableEq I] {C : Submodule ℚ (K → ℚ)}
    {A : I → Submodule ℚ (K → ℚ)} {w u : K → ℚ} {S : Finset I}


def Active (A : I → Submodule ℚ (K → ℚ)) (i : I) := ∃ u ∈ A i, ∃ a b, u a ≠ u b

omit [DecidableEq I] in
theorem increase (h : Minimal w (∏ i, A i)) {i : I} (hi : Active A i)
    (h1 : 1 ∈ A i) (T : Finset I) : (∏ t ∈ T, A t) < A i * ∏ t ∈ T, A t := by
  let P := ∏ t ∈ T, A t
  refine lt_of_le_of_ne (show P ≤ A i * P from fun x hx => by
    simpa using Submodule.mul_mem_mul h1 hx) ?_
  intro he
  let R := ∏ t ∈ Finset.univ \ T, A t
  have hh : R * P = ∏ t, A t := Finset.prod_sdiff (Finset.subset_univ T)
  have he' : A i * (∏ t, A t) = ∏ t, A t := by
    rw [← hh,mul_left_comm,← he]
  obtain ⟨u,hu,a,b,hab⟩ := hi
  refine hab (constant h ?_ a b)
  intro x hx
  have ht := Submodule.mul_mem_mul hu hx
  rwa [he'] at ht

theorem growth [Nonempty K] (h : Minimal w (∏ i, A i)) (h1 : ∀ i, 1 ∈ A i) (T : Finset I) :
    (T.filter (Active A)).card + 1 ≤ Module.finrank ℚ ↥(∏ i ∈ T, A i) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.filter_empty,Finset.card_empty,zero_add,Finset.prod_empty]
    have hp (C : Submodule ℚ (K → ℚ)) (hc : 1 ∈ C) : 0 < Module.finrank ℚ C := by
      apply Module.finrank_pos_iff.mpr
      exact ⟨0,⟨1,hc⟩,fun e => zero_ne_one (congrArg Subtype.val e)⟩
    exact hp _ (Submodule.one_le.mp le_rfl)
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi,Finset.filter_insert]
    by_cases ha : Active A i
    · rw [ite_eq_left ha,Finset.card_insert_of_notMem
        (fun hh => hi (Finset.mem_filter.mp hh).1)]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih
        (Submodule.finrank_lt_finrank_of_lt (increase h ha (h1 i) T)))
    · rw [ite_eq_right ha]
      apply ih.trans
      apply Submodule.finrank_mono
      intro x hx
      simpa using Submodule.mul_mem_mul (h1 i) hx

end

/- A relation on s evaluations with no proper zero subsum has at most s minus two active positions. -/
section
variable {K I : Type} [Fintype K] [Fintype I] [DecidableEq I] {C : Submodule ℚ (K → ℚ)}
    {A : I → Submodule ℚ (K → ℚ)} {w u : K → ℚ} {S : Finset I}


theorem proper [Nonempty K] (h : Minimal w C) (hw : ∀ i, w i ≠ 0) :
    Module.finrank ℚ C < Fintype.card K := by
  obtain ⟨i⟩ := ‹Nonempty K›
  have hh : C < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun he => ?_
    have ht := h.1 (fun j => if j = i then 1 else 0) (by rw [he]; exact Submodule.mem_top)
    exact hw i (by simpa using ht)
  simpa using Submodule.finrank_lt_finrank_of_lt hh

theorem count [Nonempty K] (h : Minimal w (∏ i, A i)) (hw : ∀ i, w i ≠ 0)
    (h1 : ∀ i, 1 ∈ A i) :
    (Finset.univ.filter (Active A)).card + 2 ≤ Fintype.card K :=
  Nat.succ_le_of_lt (lt_of_le_of_lt (growth h h1 Finset.univ) (proper h hw))

theorem fixed [Nonempty K] (h : Minimal w (∏ i, A i)) (hw : ∀ i, w i ≠ 0)
    (h1 : ∀ i, 1 ∈ A i) (hs : Fintype.card K < Fintype.card I + 2) :
    ∃ i, ∀ u ∈ A i, ∀ a b, u a = u b := by
  by_contra! hh
  have he : Finset.univ.filter (Active A) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => hh i)
  have hc := count h hw h1
  rw [he,Finset.card_univ] at hc
  exact hs.not_ge hc

end

#print axioms restrict_level
#print axioms constant
#print axioms increase
#print axioms growth
#print axioms proper
#print axioms count
#print axioms fixed

end WeightProof.Segre
