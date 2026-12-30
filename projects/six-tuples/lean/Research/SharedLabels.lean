module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.Abel

/-!
The four mixed blocks with the fourth deletion fixed. Relative errors
live in the multiplicative group of functions taking value one at
the marked point, written additively. Only cancellation of two is used.
-/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.SharedLabels

variable {V : Type} [AddCommGroup V]

structure Core (x : ℕ → V) : Prop where
  r0 : x 10 - x 13 - x 7 = 0
  r1 : x 10 - x 2 + x 5 = 0
  r2 : -x 8 - x 15 + x 5 = 0
  r3 : -x 9 - x 14 - x 2 = 0
  r5 : x 7 + x 1 - x 4 = 0
  r6 : -x 11 + x 14 - x 4 = 0
  r7 : -x 12 + x 15 + x 1 = 0
  r9 : -x 11 + x 3 + x 8 = 0
  r11 : -x 6 + x 13 + x 3 = 0
  r13 : x 12 + x 6 - x 9 = 0

def Anchored (x : ℕ → V) := x 8 = 0 ∧ x 10 = 0 ∧ x 11 = 0 ∧ x 13 = 0 ∧ x 14 = 0

variable (x : ℕ → V) (h : Core x) (t : Anchored x)
include h t

theorem first_five : x 7 = 0 ∧ x 4 = 0 ∧ x 3 = 0 ∧ x 6 = 0 ∧ x 1 = 0 := by
  obtain ⟨e8,e10,e11,e13,e14⟩ := t
  have e7 : x 7 = 0 := by simpa [e10,e13] using h.r0
  have e4 : x 4 = 0 := by simpa [e11,e14] using h.r6
  have e3 : x 3 = 0 := by simpa [e11,e8] using h.r9
  have e6 : x 6 = 0 := by simpa [e13,e3] using h.r11
  have e1 : x 1 = 0 := by simpa [e7,e4] using h.r5
  exact ⟨e7,e4,e3,e6,e1⟩

theorem only_two_torsion :
    x 5 = x 2 ∧ x 9 = x 2 ∧ x 12 = x 2 ∧ x 15 = x 2 ∧ x 2 + x 2 = 0 := by
  obtain ⟨_,_,_,e6,e1⟩ := first_five x h t
  obtain ⟨e8,e10,_,_,e14⟩ := t
  have e5 : x 5 = x 2 := sub_eq_zero.mp (by simpa [e10,sub_eq_add_neg,add_comm] using h.r1)
  have e15 : x 15 = x 2 := (sub_eq_zero.mp (by simpa [e8,e5,sub_eq_add_neg,add_comm] using h.r2 : x 2 - x 15 = 0)).symm
  have e12 : x 12 = x 2 := (sub_eq_zero.mp (by simpa [e15,e1,sub_eq_add_neg,add_comm] using h.r7 : x 2 - x 12 = 0)).symm
  have e9 : x 9 = x 2 := (sub_eq_zero.mp (by simpa [e12,e6] using h.r13 : x 2 - x 9 = 0)).symm
  have ee : -x 2 - x 2 = 0 := by simpa [e14,e9] using h.r3
  exact ⟨e5,e9,e12,e15,neg_eq_zero.mp (by rw [neg_add,← sub_eq_add_neg]; exact ee)⟩

theorem rigid (inj : ∀ a : V, a+a = 0 → a = 0) :
    x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧
    x 6 = 0 ∧ x 7 = 0 ∧ x 8 = 0 ∧ x 9 = 0 ∧ x 10 = 0 ∧
    x 11 = 0 ∧ x 12 = 0 ∧ x 13 = 0 ∧ x 14 = 0 ∧ x 15 = 0 := by
  obtain ⟨e7,e4,e3,e6,e1⟩ := first_five x h t
  obtain ⟨e5,e9,e12,e15,z⟩ := only_two_torsion x h t
  obtain ⟨e8,e10,e11,e13,e14⟩ := t
  have e2 := inj _ z
  exact ⟨e1,e2,e3,e4,e5.trans e2,e6,e7,e8,e9.trans e2,e10,e11,e12.trans e2,
    e13,e14,e15.trans e2⟩

omit h t in
theorem last_edge (a b c : V) (hs : a+b+c = 0) (ha : a = 0) (hb : b = 0) :
    c = 0 := by simpa [ha,hb] using hs

omit h t in
theorem exceptional (a : V) (ha : a+a = 0) :
    ∃ x, Core (V := V) x ∧ Anchored x ∧ x 2 = a := by
  let y : ℕ → V := fun i =>
    if i = 2 ∨ i = 5 ∨ i = 9 ∨ i = 12 ∨ i = 15 then a else 0
  refine ⟨y,?_,?_,by simp [y]⟩
  · have hn : -a = a := (neg_eq_iff_add_eq_zero).mpr ha
    constructor <;> simp [y,sub_eq_add_neg,hn,ha]
  · simp [Anchored,y]

end BeilinsonSoule.SharedLabels
