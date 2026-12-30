module

public import BeilinsonSoule.CoverCones

/-!
Families of spans of subsets of a common basis have a partition
even if the basis is infinite and the union of the subsets is proper.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Cover

open Finset Module

variable {I V E : Type*} [Fintype I] [AddCommGroup V] [Module ℚ V]

def axes (b : Basis E ℚ V) (J : I → Set E) : Rows I V :=
  fun i => Submodule.span ℚ (b '' J i)

theorem axes_basis (b : Basis E ℚ V) (J : I → Set E) :
    Nonempty (Partition (axes b J)) := by
  classical
  let pick (e : E) := if h : ∃ i, e ∈ J i then some h.choose else none
  let p (i : I) := b.constr ℚ (fun e => if pick e = some i then b e else (0 : V))
  have ev (i : I) (e : E) : p i (b e) = if pick e = some i then b e else 0 := by
    simp only [p,Basis.constr_basis]
  have owned (e : E) (i : I) (h : pick e = some i) : e ∈ J i := by
    unfold pick at h
    split at h
    · rename_i r
      exact (Option.some.inj h) ▸ r.choose_spec
    · contradiction
  refine ⟨p,?_,?_,?_⟩
  · intro i v
    have le : (⊤ : Submodule ℚ V) ≤ (axes b J i).comap (p i) := by
      rw [← b.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨e,rfl⟩
      change p i (b e) ∈ axes b J i
      rw [ev]
      split
      · rename_i h
        exact Submodule.subset_span ⟨e,owned e i h,rfl⟩
      · exact Submodule.zero_mem _
    exact le (Submodule.mem_top : v ∈ (⊤ : Submodule ℚ V))
  · intro i j v hv
    have le : axes b J j ≤ (axes b J j).comap (p i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e,he,rfl⟩
      change p i (b e) ∈ axes b J j
      rw [ev]
      split
      · exact Submodule.subset_span ⟨e,he,rfl⟩
      · exact Submodule.zero_mem _
    exact le hv
  · intro i v hv
    unfold axes at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e,he,rfl⟩ := hx
      have ex : ∃ j, e ∈ J j := ⟨i,he⟩
      have q : pick e = some ex.choose := dite_eq_left ex
      simp only [ev,q,Option.some.injEq]
      simp
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add,sum_add_distrib,hx,hy]
    | smul a x _ hx => simp only [map_smul,← smul_sum,hx]

end BeilinsonSoule.Cover
