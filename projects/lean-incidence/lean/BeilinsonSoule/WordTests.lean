module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
The word cutoff for checking a supplied trace identity in FREE-GROUPS.md.
There is no bound here on the size of the representation to be checked.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.WordTests

open Module

variable {F V α : Type*} [Field F] [AddCommGroup V] [Module F V]

def run (f : α → V →ₗ[F] V) (x : V) : List α → V
  | [] => x
  | a :: w => f a (run f x w)

def space (f : α → V →ₗ[F] V) (x : V) (k : ℕ) : Submodule F V :=
  Submodule.span F {v | ∃ w, w.length < k ∧ run f x w = v}

theorem mem (f : α → V →ₗ[F] V) (x : V) {w : List α} {k : ℕ} (e : w.length < k) :
    run f x w ∈ space f x k :=
  Submodule.subset_span ⟨w,e,rfl⟩

theorem mono (f : α → V →ₗ[F] V) (x : V) {k l : ℕ} (e : k ≤ l) :
    space f x k ≤ space f x l := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  exact mem f x (hw.trans_le e)

theorem step (f : α → V →ₗ[F] V) (x : V) (a : α) (k : ℕ) :
    space f x k ≤ (space f x (k+1)).comap (f a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  exact mem f x (w := a :: w) (by simpa using hw)

theorem plateau (f : α → V →ₗ[F] V) (x : V) {k : ℕ}
    (h : space f x (k+1) ≤ space f x k) (w : List α) : run f x w ∈ space f x k := by
  induction w with
  | nil => exact h (mem f x (w := []) (by simp))
  | cons a w ih => exact h (step f x a k ih)

variable [FiniteDimensional F V]

theorem spans (f : α → V →ₗ[F] V) (x : V) (w : List α) :
    run f x w ∈ space f x (finrank F V) := by
  by_cases h : ∃ k < finrank F V, space f x (k+1) ≤ space f x k
  · obtain ⟨k,hk,h⟩ := h
    exact mono f x hk.le (plateau f x h w)
  have size (i : ℕ) (e : i ≤ finrank F V) : i ≤ finrank F (space f x i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have lt : finrank F (space f x i) < finrank F (space f x (i+1)) := by
        by_contra! hle
        have eq := Submodule.eq_of_le_of_finrank_le
          (mono f x (Nat.le_succ i)) hle
        exact h ⟨i,e,eq.ge⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le e)) lt)
  have eq := Submodule.eq_top_of_finrank_eq (S := space f x (finrank F V))
    (le_antisymm (Submodule.finrank_le _) (size _ le_rfl))
  rw [eq]
  trivial

theorem cutoff (f : α → V →ₗ[F] V) (x : V) (p : V →ₗ[F] F)
    (test : ∀ w : List α, w.length < finrank F V → p (run f x w) = 0) :
    ∀ w : List α, p (run f x w) = 0 := by
  have le : space f x (finrank F V) ≤ LinearMap.ker p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact test w hw
  exact fun w => le (spans f x w)

/-- A weighted sum of diagonal entries covers traces on any chosen blocks. -/
def readout {m : Type*} [Fintype m] (c : m → F) : Matrix m m F →ₗ[F] F where
  toFun M := ∑ i, c i * M i i
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t X := by
    simp [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The alphabet may include formal inverse letters. A direct sum matrix with
appropriate diagonal weights tests an arbitrary linear combination of traces. -/
theorem matrix_test {m : Type*} [Fintype m] [DecidableEq m] (f : α → Matrix m m F) (c : m → F)
    (test : ∀ w : List α, w.length < Fintype.card m ^ 2 →
      ∑ i, c i * (w.map f).prod i i = 0) :
    ∀ w : List α, ∑ i, c i * (w.map f).prod i i = 0 := by
  let T := fun a => mulLeftLinearMap m F (f a)
  have e (w : List α) : run T (1 : Matrix m m F) w = (w.map f).prod := by
    induction w with
    | nil => simp [run]
    | cons a w ih => simp [run, ih, T]
  have h : ∀ w : List α, w.length < finrank F (Matrix m m F) →
      readout c (run T 1 w) = 0 := by
    intro w hw
    rw [e]
    exact test w (by simpa [Module.finrank_matrix, pow_two] using hw)
  intro w
  have k := cutoff T 1 (readout c) h w
  rw [e] at k
  exact k

end BeilinsonSoule.WordTests
