module

public import BeilinsonSoule.PathCone

/-!
The cut and winding formula (13) of FREE-PATHS.md on arbitrary words.
The two extra labels are Y = none and X = some none. Only occurrences of
X give terms. The two flanking inverse steps for a backward cut disappear
when the two new labels are erased.
-/

@[expose] public section

namespace BeilinsonSoule.PathTurns

open PathCone

variable {F α : Type*} [Field F]

abbrev Letter (α : Type*) := Option (Option α)

def old (w : List (Letter α)) : List α := erase (erase w)

def turns : List (Letter α) → ℤ
  | [] => 0
  | none :: t => - turns t
  | some none :: t => 1 - turns t
  | some (some _) :: t => turns t

def yCount : List (Letter α) → ℕ
  | [] => 0
  | none :: t => yCount t + 1
  | some _ :: t => yCount t

/-- Start a cut scan after prefix u. Each step changes the orientation. -/
def scan (f : List α → F) (u : List (Letter α)) : List (Letter α) → F
  | [] => 0
  | none :: t => -scan f (u ++ [none]) t
  | some none :: t =>
      2 * f (old t ++ old u) - scan f (u ++ [some none]) t
  | some (some a) :: t => -scan f (u ++ [some (some a)]) t

def cut (f : List α → F) (w : List (Letter α)) : F :=
  if yCount w % 2 = 0 then scan f [] w else 0

def bott (w : List (Letter α)) : ℤ :=
  if turns w % 2 = 0 then 2 * turns w else 0

theorem signs (f : List α → F) (rot : ∀ a t, f (a :: t) = -f (t ++ [a]))
    (u w : List (Letter α)) :
    scan f u w = (2 * (turns w : F)) * f (old w ++ old u) := by
  induction w generalizing u with
  | nil => simp [turns, scan]
  | cons a t ih =>
    match a with
    | none =>
      rw [scan, ih]
      simp [turns, old, erase]
    | some none =>
      rw [scan, ih]
      simp [turns, old, erase]
      ring
    | some (some a) =>
      rw [scan, ih]
      simp [turns, old, erase, rot]

theorem parity (w : List (Letter α)) :
    (turns w + (yCount w : ℤ) + (old w).length) % 2 = (w.length : ℤ) % 2 := by
  induction w with
  | nil => simp [turns, old, yCount, erase]
  | cons a t ih =>
    match a with
    | none | some none | some (some _) =>
      simp only [turns, yCount, old, erase, List.length_cons] at ih ⊢
      omega

theorem winding (f : List α → F) (rot : ∀ a t, f (a :: t) = -f (t ++ [a]))
    (odd : ∀ v, v.length % 2 = 1 → f v = 0)
    (w : List (Letter α)) (loop : w.length % 2 = 0) :
    cut f w = (bott w : F) * f (old w) := by
  unfold cut bott
  rw [signs f rot]
  have z : old ([] : List (Letter α)) = [] := rfl
  rw [z, List.append_nil]
  by_cases ho : (old w).length % 2 = 1
  · simp [odd _ ho]
  have hp := parity w
  have he : yCount w % 2 = 0 ↔ turns w % 2 = 0 := by omega
  by_cases h : yCount w % 2 = 0
  · simp [h, he.mp h]
  · simp [h, mt he.mpr h]

end BeilinsonSoule.PathTurns
