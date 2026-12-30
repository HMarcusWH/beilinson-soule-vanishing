module

public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Field.Rat

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Grids

open Finset

abbrev I := Fin 3
abbrev Table (G : Type*) := I → I → G

variable {G : Type*} [AddCommGroup G]

def Bal (A : Table G) : Prop :=
  (∀ i, ∑ j, A i j = 0) ∧ (∀ j, ∑ i, A i j = 0)

def atom (i j : I) (x : G) : Table G :=
  fun a b => if i=a ∧ j=b then x else 0

def box (i u j v : I) (x : G) : Table G :=
  atom i j x - atom i v x - atom u j x + atom u v x

theorem bal_add {A B : Table G} (ha : Bal A) (hb : Bal B) : Bal (A+B) := by
  constructor
  · intro i
    simp only [Pi.add_apply, sum_add_distrib, ha.1, hb.1, add_zero]
  · intro j
    simp only [Pi.add_apply, sum_add_distrib, ha.2, hb.2, add_zero]

theorem bal_sum {J : Type*} (s : Finset J) (A : J → Table G)
    (h : ∀ i ∈ s, Bal (A i)) : Bal (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bal]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact bal_add (h _ (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem atom_row (i j a : I) (x : G) :
    ∑ b, atom i j x a b = if i=a then x else 0 := by
  by_cases h : i=a
  · simp [atom, h]
  · simp [atom, h]

theorem atom_col (i j b : I) (x : G) :
    ∑ a, atom i j x a b = if j=b then x else 0 := by
  by_cases h : j=b
  · simp [atom, h]
  · simp [atom, h]

theorem bal_box (i u j v : I) (x : G) : Bal (box i u j v x) := by
  constructor
  · intro a
    simp only [box, Pi.sub_apply, Pi.add_apply, sum_add_distrib, sum_sub_distrib,
      atom_row]
    abel
  · intro b
    simp only [box, Pi.sub_apply, Pi.add_apply, sum_add_distrib, sum_sub_distrib,
      atom_col]
    abel

theorem box_corner {i u j v : I} (hu : u ≠ i) (hv : v ≠ j) (x : G) :
    box i u j v x i j = x := by simp [box, atom, hu, hv]

theorem box_support (i u j v a b : I) (x : G) (h : box i u j v x a b ≠ 0) :
    (i=a ∨ u=a) ∧ (j=b ∨ v=b) := by
  constructor
  · by_contra hn
    simp only [not_or] at hn
    simp [box, atom, hn.1, hn.2] at h
  · by_contra hn
    simp only [not_or] at hn
    simp [box, atom, hn.1, hn.2] at h

theorem spare (i : I) : ∃ u v : I, u ≠ i ∧ v ≠ i ∧ u ≠ v := by
  fin_cases i
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩

theorem boxes_meet {i u u' j v v' a b : I} {x y : G}
    (hu : u ≠ u') (hv : v ≠ v')
    (h₁ : box i u j v x a b ≠ 0) (h₂ : box i u' j v' y a b ≠ 0) :
    i=a ∧ j=b := by
  obtain ⟨p,q⟩ := box_support _ _ _ _ _ _ _ h₁
  obtain ⟨r,s⟩ := box_support _ _ _ _ _ _ _ h₂
  constructor
  · by_contra hn
    exact hu ((p.resolve_left hn).trans (r.resolve_left hn).symm)
  · by_contra hn
    exact hv ((q.resolve_left hn).trans (s.resolve_left hn).symm)

theorem atom_sum (A : Table G) : (∑ i, ∑ j, atom i j (A i j)) = A := by
  funext a b
  simp only [sum_apply, atom, ite_and]
  simp

end BeilinsonSoule.Grids
