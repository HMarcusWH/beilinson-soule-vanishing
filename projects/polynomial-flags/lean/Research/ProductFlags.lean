module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Abel

/-!
The quotient flag graphs at one and two marks, and the difference
of two labelled apartment cycles. Geometric orbit classification
is a separate step.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.FlagEquations

variable {V : Type} [AddCommGroup V]

theorem path_four (a b c d : V) (x : a+b = 0) (y : c+d = 0)
    (u : a = 0) (v : b+c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [u,zero_add] at x
  rw [x,zero_add] at v
  rw [v,zero_add] at y
  exact ⟨u,x,v,y⟩

theorem path_leaf (a b c d : V) (leaf : d = 0)
    (x : a+b+d = 0) (y : b+c = 0) (cap : a = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [leaf,add_zero,cap,zero_add] at x
  rw [x,zero_add] at y
  exact ⟨cap,x,y,leaf⟩

theorem path_middle (a b c d : V) (x : a+b = 0) (y : b+c = 0)
    (z : c+d = 0) (cap : a = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  path_four a b c d x z cap y

variable {I A F M : Type} [Fintype I] [AddCommGroup M]
  (e : A → I → Bool → F) (σ : Equiv.Perm I)

def walk (u : F → M) (a : A) :=
  ∑ i : I, (u (e a i true) - u (e a i false))

theorem plane (u : F → M) (a : A)
    (h : ∀ i, u (e a i true) = u (e a i false)) :
    walk e u a = 0 :=
  Finset.sum_eq_zero fun i _ => sub_eq_zero.mpr (h i)

theorem line (u : F → M) (a : A)
    (h : ∀ i, u (e a i false) = u (e a (σ i) true)) :
    walk e u a = 0 := by
  rw [walk,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (by simp_rw [h]; exact (Equiv.sum_comp σ (fun i => u (e a i true))).symm)

theorem cusp (u : F → M) (a b : A)
    (h : ∀ i j, u (e a i j) = u (e b i j)) :
    walk e u a - walk e u b = 0 := by
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i _
  rw [h,h]

variable {R : Type} [Ring R]

def cycle (R : Type) [Ring R] (a b : A) : F →₀ R :=
  walk e (fun x => Finsupp.single x 1) a - walk e (fun x => Finsupp.single x 1) b

theorem project (u : (F →₀ R) →+ M) (a b : A) :
    u (cycle e R a b) =
      walk e (fun x => u (Finsupp.single x 1)) a -
      walk e (fun x => u (Finsupp.single x 1)) b := by
  simp only [cycle,walk,map_sub,map_sum]

theorem entry (inj : ∀ a i s b j t, e a i s = e b j t ↔ a=b ∧ i=j ∧ s=t)
    (a b : A) (hne : a ≠ b) (i : I) :
    cycle e R a b (e a i true) = 1 := by
  classical
  simp [cycle,walk,Finsupp.single_apply,inj,hne]

theorem nonzero [Nontrivial R] (inj : ∀ a i s b j t, e a i s = e b j t ↔ a=b ∧ i=j ∧ s=t)
    (a b : A) (hne : a ≠ b) (i : I) :
    cycle e R a b ≠ 0 := by
  intro h
  have t := entry (R:=R) e inj a b hne i
  rw [h,Finsupp.zero_apply] at t
  exact zero_ne_one t

end BeilinsonSoule.FlagEquations
