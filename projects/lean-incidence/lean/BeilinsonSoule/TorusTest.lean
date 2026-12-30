module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.Ring

/-!
The common-torus test of POLYNOMIAL-TEST.md. Arbitrary signed multiplicities
and arbitrary common weight coordinates are allowed. The positive factorial
used to normalize a moment does not affect its vanishing.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.TorusTest

open Finset Polynomial
variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

def value (w x : ι → ℚ) : ℚ := ∑ i, w i * x i

def test (q : ℕ) (c : α → ℚ) (w : α → ι → ℚ) (x : ι → ℚ) : ℚ :=
  ∑ a, c a * (value (w a) x)^q

def step (x : ι → ℚ) (i : ι) (t : ℚ) : ι → ℚ :=
  fun j => x j + if j = i then t else 0

theorem value_step (w x : ι → ℚ) (i : ι) (t : ℚ) :
    value w (step x i t) = value w x + w i * t := by
  simp [step, value, mul_add, sum_add_distrib, mul_ite]

def linePoly (q : ℕ) (c : α → ℚ) (w : α → ι → ℚ) (x : ι → ℚ) (i : ι) : ℚ[X] :=
  ∑ a, C (c a) * (C (value (w a) x) + C (w a i) * X)^q

theorem eval_line (q : ℕ) (c : α → ℚ) (w : α → ι → ℚ) (x : ι → ℚ) (i : ι) (t : ℚ) :
    (linePoly q c w x i).eval t = test q c w (step x i t) := by
  simp [test, linePoly, eval_finsetSum, value_step]

omit [DecidableEq ι] in
theorem bound (q : ℕ) (c : α → ℚ) (w : α → ι → ℚ) (x : ι → ℚ) (i : ι) :
    (linePoly q c w x i).natDegree ≤ q := by
  apply natDegree_sum_le_of_forall_le
  intro a _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow]
  have h : (C (value (w a) x) + C (w a i) * X).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  simpa using Nat.mul_le_mul_left q h

def small (q : ℕ) (t : ℚ) := ∃ k : Fin (q+1), t = (k.val : ℚ)

/-- A signed moment on a common torus is determined in all weights by
the grid of integers between zero and the weight. -/
theorem grid (q : ℕ) (c : α → ℚ) (w : α → ι → ℚ)
    (h : ∀ x : ι → ℚ, (∀ i, small q (x i)) → test q c w x = 0) :
    ∀ x, test q c w x = 0 := by
  have aux (s : Finset ι) : ∀ x, (∀ j ∉ s, small q (x j)) → test q c w x = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun x hx => h _ (fun j => hx j (notMem_empty _))
    | @insert i s _ ih =>
      intro x hx
      let f : Fin (q+1) → ℚ := fun k => k.val - x i
      have inj : Function.Injective f := by
        intro a b e
        apply Fin.ext
        have h' : (a.val : ℚ) = b.val := sub_left_inj.mp (show (a.val : ℚ) - x i = b.val - x i from e)
        exact_mod_cast h'
      have van (k : Fin (q+1)) : (linePoly q c w x i).eval (f k) = 0 := by
        rw [eval_line]
        apply ih
        intro j hj
        by_cases e : j = i
        · subst j
          exact ⟨k,by simp [step, f]⟩
        · simpa [step,e] using hx j (by simp [e,hj])
      have zero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
        (linePoly q c w x i) inj van (by
          rw [Fintype.card_fin]
          exact Nat.lt_succ_of_le (bound q c w x i))
      have v := eval_line q c w x i 0
      rw [zero,eval_zero] at v
      have hz : step x i 0 = x := by funext j; simp [step]
      rwa [hz, eq_comm] at v
  exact fun x => aux univ x (by simp)


def unitAt (i : ι) : ι → ℚ := fun j => if j = i then 1 else 0

def polar (c : α → ℚ) (w : α → ι → ℚ) (x y : ι → ℚ) : ℚ :=
  ∑ a, c a * value (w a) x * value (w a) y

def coeff (c : α → ℚ) (w : α → ι → ℚ) (i j : ι) : ℚ :=
  ∑ a, c a * w a i * w a j

omit [DecidableEq ι] in
theorem polarization (c : α → ℚ) (w : α → ι → ℚ) (x y : ι → ℚ) :
    test 2 c w (x + y) = test 2 c w x + test 2 c w y + 2 * polar c w x y := by
  unfold test polar
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [value, Pi.add_apply, mul_add, sum_add_distrib]
  ring

omit [DecidableEq ι] in
theorem expand_left (c : α → ℚ) (w : α → ι → ℚ) (x y : ι → ℚ) :
    polar c w x y = ∑ i, x i * ∑ a, c a * w a i * value (w a) y := by
  unfold polar
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset ι))]
  apply sum_congr rfl
  intro a _
  unfold value
  rw [mul_assoc, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem quad (c : α → ℚ) (w : α → ι → ℚ)
    (diag : ∀ i, test 2 c w (unitAt i) = 0)
    (cross : ∀ i j, i ≠ j → test 2 c w (unitAt i + unitAt j) = 0) :
    ∀ x, test 2 c w x = 0 := by
  have eq (i j : ι) : coeff c w i j = 0 := by
    by_cases h : i = j
    · subst j
      simpa [test, coeff, value, unitAt, mul_ite, sq, mul_assoc] using diag i
    · have hp := polarization c w (unitAt i) (unitAt j)
      rw [cross i j h, diag, diag, zero_add, zero_add] at hp
      have h0 := (mul_eq_zero.mp hp.symm).resolve_left (by decide)
      simpa [polar, value, unitAt, mul_ite, coeff] using h0
  intro x
  have h : polar c w x x = 0 := by
    rw [expand_left]
    apply sum_eq_zero
    intro i _
    have ht : ∑ a, c a * w a i * value (w a) x = 0 := by
      simp only [value, mul_sum, ← mul_assoc]
      rw [sum_comm]
      apply sum_eq_zero
      intro j _
      rw [← sum_mul]
      exact mul_eq_zero_of_left (eq i j) _
    rw [ht, mul_zero]
  simpa [polar, test, sq, mul_assoc] using h

end BeilinsonSoule.TorusTest
