module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Module

/-!
For a moved deletion i, postcompose a permutation by the transposition
of i and its image. The corrected permutation fixes i. The square test
distinguishes the Klein four group from a three-cycle on the other marks.
-/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.MatchingCounts

abbrev Mark := Fin 5
abbrev Map5 := Mark → Mark

def twin : Map5 := fun i => match i.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | _ => 3
def four : Map5 := fun i => match i.val with
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 1
def triple : Map5 := fun i => match i.val with
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | _ => 3

def turn (g : Map5) (i j : Mark) :=
  if g j = i then g i else if g j = g i then i else g j

theorem turn_fixed (g : Map5) (i : Mark) : turn g i i = i := by
  by_cases h : g i = i <;> simp [turn,h]

def isTwo (g : Map5) : Bool :=
  (g (g 0) == 0) && (g (g 1) == 1) && (g (g 2) == 2) &&
    (g (g 3) == 3) && (g (g 4) == 4)

def kind (g : Map5) (i : Mark) : ℕ :=
  if g i = i then 0 else if isTwo (turn g i) then 1 else 2

def kinds (g : Map5) := [kind g 0,kind g 1,kind g 2,kind g 3,kind g 4]

theorem counts_two : kinds twin = [0,0,0,1,1] := by decide
theorem counts_four : kinds four = [0,2,2,2,2] := by decide
theorem counts_mixed : kinds triple = [1,1,1,2,2] := by decide

def odd5 (g : Map5) : Bool :=
  let add (i j : Mark) := if g i > g j then 1 else 0
  ((add 0 1 + add 0 2 + add 0 3 + add 0 4 + add 1 2 +
    add 1 3 + add 1 4 + add 2 3 + add 2 4 + add 3 4) % 2 == 1)

theorem signs : odd5 twin = true ∧ odd5 four = true ∧ odd5 triple = true := by decide

def sameList (f : Map5) := [f 0,f 1,f 2,f 3,f 4]

def rev4 : Map5 := fun i => match i.val with
  | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 2 | _ => 3
def rev3 : Map5 := fun i => match i.val with
  | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 4 | _ => 3

theorem inverses :
    sameList (twin ∘ twin) = sameList id ∧
    sameList (four ∘ rev4) = sameList id ∧
    sameList (triple ∘ rev3) = sameList id := by decide

variable {W : Type} [AddCommGroup W] [Module ℚ W]

def term (x y : W) (j : ℕ) := if j = 0 then 0 else if j = 1 then -x else -y

def total (g : Map5) (x y : W) := ((kinds g).map (term x y)).sum

theorem weights_two (x y : W) : total twin x y = -(2:ℚ) • x := by
  rw [total,counts_two]; simp [term]; module

theorem weights_four (x y : W) : total four x y = -(4:ℚ) • y := by
  rw [total,counts_four]; simp [term]; module

theorem weights_mixed (x y : W) : total triple x y = -(3:ℚ) • x - (2:ℚ) • y := by
  rw [total,counts_mixed]; simp [term]; module

theorem combination (x y : W) :
    (3:ℚ) • total twin x y + total four x y - (2:ℚ) • total triple x y = 0 := by
  rw [weights_two,weights_four,weights_mixed]
  module

end BeilinsonSoule.MatchingCounts
