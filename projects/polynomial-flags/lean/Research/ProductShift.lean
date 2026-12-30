module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
The derivative label survives the initial Borel quotient. A shear
translates one such label. The two arguments below only use the
finite support of each individual chamber chain.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.LabelShift

variable {k C F : Type} [Field k] [AddCommGroup C] [Module k C]

theorem outside (p : C →ₗ[k] (F →₀ k)) (A : Finset C)
    (i : F) (hi : ∀ a ∈ A, p a i = 0)
    (c : C) (hc : p c i ≠ 0) : c ∉ Submodule.span k (A : Set C) := by
  let eval : C →ₗ[k] k :=
    { toFun := fun x => p x i
      map_add' := by intro x y; simp
      map_smul' := by intro a y; simp }
  have le : Submodule.span k (A : Set C) ≤ LinearMap.ker eval :=
    Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr (hi x hx)
  exact fun h => hc (LinearMap.mem_ker.mp (le h))

variable {T : Type} [AddCommGroup T]

theorem escape [Infinite T] (p : C →ₗ[k] (F →₀ k))
    (tag : F → T) (orbit : T → C) (c : C) (i : F)
    (moving : ∀ t, ∃ j, tag j = tag i + t ∧ p (orbit t) j = p c i)
    (hi : p c i ≠ 0) (A : Finset C) :
    ∃ t, orbit t ∉ Submodule.span k (A : Set C) := by
  classical
  let B := (A.biUnion fun a => (p a).support).image (fun j => tag j - tag i)
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset B
  obtain ⟨j,hj,hc⟩ := moving t
  refine ⟨t,outside p A j ?_ (orbit t) (by rwa [hc])⟩
  intro a ha
  by_contra he
  apply ht
  exact Finset.mem_image.mpr ⟨j,Finset.mem_biUnion.mpr
    ⟨a,ha,Finsupp.mem_support_iff.mpr he⟩,by rw [hj,add_sub_cancel_left]⟩

theorem finite_forces_zero [Infinite T] (p : C →ₗ[k] (F →₀ k))
    (inj : Function.Injective p) (tag : F → T) (orbit : T → C) (c : C)
    (moving : ∀ t i, ∃ j, tag j = tag i + t ∧ p (orbit t) j = p c i)
    (A : Finset C) (ha : ∀ t, orbit t ∈ Submodule.span k (A : Set C)) :
    c = 0 := by
  apply inj
  rw [map_zero]
  ext i
  rw [Finsupp.zero_apply]
  by_contra hi
  obtain ⟨t,ht⟩ := escape p tag orbit c i (fun t => moving t i) hi A
  exact ht (ha t)

theorem extreme (x a : ℤ →₀ k) (hx : x ≠ 0) (ha : a ≠ 0) :
    ∃ j : ℤ, ∑ i ∈ a.support, a i * x (j-i) ≠ 0 := by
  classical
  have xn := Finsupp.support_nonempty_iff.mpr hx
  have an := Finsupp.support_nonempty_iff.mpr ha
  let m := x.support.max' xn
  let n := a.support.max' an
  have hm : m ∈ x.support := Finset.max'_mem _ _
  have hn : n ∈ a.support := Finset.max'_mem _ _
  refine ⟨m+n,?_⟩
  rw [Finset.sum_eq_single_of_mem n hn, add_sub_cancel_right]
  · exact mul_ne_zero (Finsupp.mem_support_iff.mp hn) (Finsupp.mem_support_iff.mp hm)
  · intro j hj ne
    have e : j < n := lt_of_le_of_ne (Finset.le_max' _ _ hj) ne
    have h : m+n-j ∉ x.support := by
      intro hi
      have hh : m+n-j ≤ m := Finset.le_max' _ _ hi
      omega
    rw [Finsupp.notMem_support_iff.mp h,mul_zero]

theorem independent (y : ℤ → C) (x : ℤ →₀ k) (hx : x ≠ 0) (ev : ℤ → C →ₗ[k] k)
    (trans : ∀ j i, ev j (y i) = x (j-i)) (a : ℤ →₀ k)
    (ha : ∑ i ∈ a.support, a i • y i = 0) : a = 0 := by
  by_contra ne
  obtain ⟨j,hj⟩ := extreme x a hx ne
  have e := congrArg (ev j) ha
  simp only [map_sum,map_smul,trans,smul_eq_mul,map_zero] at e
  exact hj e

end BeilinsonSoule.LabelShift
