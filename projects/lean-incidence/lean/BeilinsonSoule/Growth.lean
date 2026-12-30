module

public import BeilinsonSoule.Overlap
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Ring

/-!
Sharp accounting of the intersections used by a sequence of balls.
Each group element is counted for every remaining level of its overlap.
-/

@[expose] public section

namespace BeilinsonSoule.Overlap

open Finset

variable {G : Type*} [Group G] [DecidableEq G]

def cost (A B : Finset G) (t : ℕ) := ∑ g ∈ B, (t - gap A (move g A))

theorem budget (A B : Finset G) : cost A B A.card ≤ A.card * A.card := by
  apply le_trans _ (mass A B)
  apply sum_le_sum
  intro g _
  rw [gap, card_sdiff, inter_comm]
  omega

theorem increase {A B W : Finset G} {t : ℕ}
    (sub : W ⊆ B) (h : ∀ g ∈ W, gap A (move g A) ≤ t) (z : ℕ) :
    cost A B t + z * W.card ≤ cost A B (t+z) := by
  have e : z * W.card = ∑ g ∈ B, if g ∈ W then z else 0 := by
    have r : B.filter (· ∈ W) = W := by
      ext g
      exact mem_filter.trans (and_iff_right_of_imp (fun x => sub x))
    rw [← sum_filter, r]
    simp [Nat.mul_comm]
  rw [cost, cost, e, ← sum_add_distrib]
  apply sum_le_sum
  intro g _
  by_cases hg : g ∈ W
  · rw [ite_eq_left hg]
    have x := h g hg
    omega
  · rw [ite_eq_right hg]
    omega

/-- Sum the increasing lower bounds for the first r blocks of D levels. -/
private theorem blocks {F : ℕ → ℕ} {D r : ℕ}
    (step : ∀ j < r, 6 * F (D*j) + 3*D*(2+j*(j+1)) ≤ 6 * F (D*(j+1))) :
    D*r^3 + 5*D*r ≤ 6 * F (D*r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have prev := ih fun j hj => step j (by omega)
    have h := step r (Nat.lt_succ_self _)
    have e : D*(r+1)^3 + 5*D*(r+1) =
        D*r^3 + 5*D*r + 3*D*(2+r*(r+1)) := by ring
    rw [e]
    exact (Nat.add_le_add_right prev _).trans h

/-- An induced function with all the stipulated increments exceeds the budget. -/
theorem excess {F : ℕ → ℕ} {D N : ℕ} (p : 0 < D) (sizeN : 6*D^2 ≤ N)
    (step : ∀ j t z, D*j ≤ t → t+z ≤ N →
      2 * F t + z * (2+j*(j+1)) ≤ 2 * F (t+z)) : N*N < F N := by
  have e : D*(6*D) = 6*D^2 := by ring
  have low : 6 * (6*D^2)*(6*D^2) + 30*D^2 ≤ 6 * F (6*D^2) := by
    have b : D*(6*D)^3 + 5*D*(6*D) ≤ 6 * F (D*(6*D)) := by
      apply blocks
      intro j hj
      have u := Nat.mul_le_mul_left D (show j+1 ≤ 6*D from hj)
      rw [e, Nat.mul_succ] at u
      have h := step j (D*j) D le_rfl (u.trans sizeN)
      rw [Nat.mul_succ D j, Nat.mul_assoc 3 D]
      omega
    rw [e] at b
    exact (show 6 * (6*D^2)*(6*D^2) + 30*D^2 = D*(6*D)^3 + 5*D*(6*D) by ring).le.trans b
  suffices ∀ t, 6*D^2 ≤ t → t ≤ N → t*t < F t from this N sizeN le_rfl
  intro t t0
  induction t0 with
  | refl =>
    intro _
    have dp := Nat.pow_pos (n := 2) p
    rw [Nat.mul_assoc 6 (6*D^2)] at low
    omega
  | @step t ht ih =>
    intro tn
    have prev := ih (by omega)
    let j := t / D
    have large : 6*D ≤ j := (Nat.le_div_iff_mul_le p).mpr (by
      have u : 6*D * D = 6*D^2 := by ring
      exact u.le.trans ht)
    have a : D*j ≤ t := (Nat.mul_comm _ _).le.trans (Nat.div_mul_le_self t D)
    have b : t < D*(j+1) := Nat.lt_mul_div_succ t p
    have c := Nat.mul_le_mul_right (j+1) large
    rw [Nat.mul_assoc] at c
    have h := step j t 1 a tn
    change 2 * F t + 1 * (2+j*(j+1)) ≤ 2 * F t.succ at h
    rw [Nat.one_mul] at h
    rw [Nat.succ_mul, Nat.mul_succ]
    omega

/-- A ball with subquadratic size occurs before displacements exhaust the set.
No assumption of monotonicity on W is required. -/
theorem slow (A : Finset G) (W : ℕ → Finset G) {D : ℕ} (p : 0 < D)
    (sizeN : 6*D^2 ≤ A.card)
    (motion : ∀ j, ∀ g ∈ W j, gap A (move g A) ≤ D*j) :
    ∃ j, D*j ≤ A.card ∧ 2*(W j).card < 2+j*(j+1) := by
  let B := (range (A.card+1)).biUnion W
  by_contra no
  apply Nat.not_lt_of_le (budget A B)
  apply excess p sizeN
  intro j t z hj ht
  have short : D*j ≤ A.card := by omega
  have big : 2+j*(j+1) ≤ 2*(W j).card := Nat.le_of_not_gt (fun e => no ⟨j, short, e⟩)
  have lim : j ≤ A.card := le_trans (Nat.le_mul_of_pos_left j p) short
  have sub : W j ⊆ B := fun _ h =>
    mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), h⟩
  have inc := increase (A := A) (t := t) sub (fun g hg => (motion j g hg).trans hj) z
  have b := Nat.mul_le_mul_left z big
  rw [← Nat.mul_assoc, Nat.mul_comm z 2, Nat.mul_assoc] at b
  omega

end BeilinsonSoule.Overlap
