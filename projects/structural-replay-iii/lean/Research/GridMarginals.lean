module

public import Research.GridClean

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Grids

open Finset Submodule

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]
variable (e : G → V)

def Compatible (A : Table V) : Prop :=
  (∀ i j, A i j ∈ Mass e) ∧ (∀ i, ∑ j, A i j ∈ Quad e) ∧
  (∀ j, ∑ i, A i j ∈ Quad e)

theorem zero_moment (he : e 0 = 0) (f : I → G) (h : ∑ i, f i = 0) :
    ∑ i, e (f i) ∈ Quad e := by
  rw [Fin.sum_univ_three] at h ⊢
  have H := (Quad e).add_mem (second e (f 0+f 1) (f 2)) (second e (f 0) (f 1))
  rw [h,he] at H
  rw [show e (f 0)+e (f 1)+e (f 2) =
    -(0-e (f 0+f 1)-e (f 2)+(e (f 0+f 1)-e (f 0)-e (f 1))) by abel]
  exact (Quad e).neg_mem H

theorem required (he : e 0 = 0) {A : Table V} (ha : A ∈ Reach e) :
    Compatible e A := by
  unfold Reach at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b,hb⟩,rfl⟩ := hx
    refine ⟨fun i j => subset_span (Set.mem_range_self (b i j)), ?_, ?_⟩
    · exact fun i => zero_moment e he (b i) (hb.1 i)
    · exact fun j => zero_moment e he (fun i => b i j) (hb.2 j)
  | zero => simp [Compatible]
  | add x y _ _ hx hy =>
    simp only [Compatible,Pi.add_apply,Finset.sum_add_distrib]
    exact ⟨fun i j => (Mass e).add_mem (hx.1 i j) (hy.1 i j),
      fun i => (Quad e).add_mem (hx.2.1 i) (hy.2.1 i),
      fun j => (Quad e).add_mem (hx.2.2 j) (hy.2.2 j)⟩
  | smul r x _ hx =>
    simp only [Compatible,Pi.smul_apply,Fin.sum_univ_three,← smul_add]
    have H := hx.2
    simp only [Fin.sum_univ_three] at H
    exact ⟨fun i j => (Mass e).smul_mem _ (hx.1 i j),
      fun i => (Quad e).smul_mem r (H.1 i),
      fun j => (Quad e).smul_mem r (H.2 j)⟩

theorem last_in {S : Submodule ℚ V} {f : I → V}
    (h : ∑ i, f i ∈ S) (h₀ : f 0 ∈ S) (h₁ : f 1 ∈ S) : f 2 ∈ S := by
  rw [Fin.sum_univ_three] at h
  exact (S.add_mem_iff_right (S.add_mem h₀ h₁)).mp h

theorem boundary {S : Submodule ℚ V} (A : Table V)
    (h : ∀ i j, i ≠ 2 → j ≠ 2 → A i j = 0)
    (hr : ∀ i, ∑ j, A i j ∈ S) (hc : ∀ j, ∑ i, A i j ∈ S) :
    ∀ i j, A i j ∈ S := by
  have H (i : I) (hi : i ≠ 2) (j : I) : A i j ∈ S := by
    by_cases hj : j = 2
    · rw [hj]
      exact last_in (hr i) (by rw [h _ _ hi (by decide)]; exact S.zero_mem)
        (by rw [h _ _ hi (by decide)]; exact S.zero_mem)
    · rw [h i j hi hj]
      exact S.zero_mem
  intro i j
  by_cases hi : i = 2
  · rw [hi]
    exact last_in (f := fun i => A i j) (hc j)
      (H 0 (by decide) j) (H 1 (by decide) j)
  · exact H i hi j

theorem sufficient (he : e 0 = 0) {A : Table V} (ha : Compatible e A) :
    A ∈ Reach e := by
  have H : A-clean A ∈ Reach e := by
    apply all_quad e he
    apply boundary
    · intro i j hi hj
      simp only [Pi.sub_apply,clean_corner A hi hj,sub_self]
    · intro i
      simpa only [Pi.sub_apply, sum_sub_distrib,(bal_clean A).1 i, sub_zero] using ha.2.1 i
    · intro j
      simpa only [Pi.sub_apply, sum_sub_distrib,(bal_clean A).2 j, sub_zero] using ha.2.2 j
  exact ((Reach e).sub_mem_iff_left (clean_mem e he ha.1)).mp H

/-- All signed marginal changes are detected by the cell masses and line moments. -/
theorem signed_marginals (he : e 0 = 0) (A : Table V) :
    A ∈ Reach e ↔ Compatible e A := ⟨required e he, sufficient e he⟩

end BeilinsonSoule.Grids
