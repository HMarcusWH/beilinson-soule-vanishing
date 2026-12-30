module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.Ring

/-!
Numerical degree estimates for the relative tensor in TWO-DIRECTIONS
and the trace coefficients in FREE-GROUPS. No motivic comparison
is formalized here.
-/

@[expose] public section

namespace BeilinsonSoule.BarWeights

def weight (w : List (ℕ × ℕ)) := (w.map Prod.fst).sum
def degree (w : List (ℕ × ℕ)) := (w.map Prod.snd).sum

theorem positive (w : List (ℕ × ℕ)) (pos : ∀ a ∈ w, 0 < a.1) :
    w.length ≤ weight w := by
  induction w with
  | nil => simp [weight]
  | cons a w ih =>
    have h := ih (fun b hb => pos b (List.mem_cons_of_mem _ hb))
    have ha := pos a (List.mem_cons_self ..)
    simp only [weight, List.length_cons, List.map_cons, List.sum_cons] at *
    omega

theorem sum_cut (w : List (ℕ × ℕ)) (cut : ∀ a ∈ w, a.2 < 2*a.1) :
    degree w + w.length ≤ 2 * weight w := by
  induction w with
  | nil => simp [weight, degree]
  | cons a w ih =>
    have h := ih (fun b hb => cut b (List.mem_cons_of_mem _ hb))
    have ha := cut a (List.mem_cons_self ..)
    simp only [weight, degree, List.length_cons, List.map_cons, List.sum_cons] at *
    omega

theorem piece (w : List (ℕ × ℕ)) (pos : ∀ a ∈ w, 0 < a.1)
    (len : 2 ≤ w.length) (a : ℕ × ℕ) (occ : a ∈ w) : a.1 < weight w := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem occ
  have p := positive l (fun b h => pos b (List.mem_append_left _ h))
  have p' := positive r (fun b h => pos b
    (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
  simp only [weight, List.length_cons, List.length_append, List.map_append,
    List.map_cons, List.sum_append, List.sum_cons] at *
  omega

/-- At the first failing weight all the factors are in the lower range.
The extra contribution s from the interior bar entries is included. -/
theorem tensor_bound (w : List (ℕ × ℕ)) (s q : ℕ) (len : w.length = s+2)
    (wt : weight w = q) (pos : ∀ a ∈ w, 0 < a.1)
    (lower : ∀ a ∈ w, a.1 < q → a.2 < 2*a.1) :
    degree w + s + 2 ≤ 2*q := by
  have h := sum_cut w fun a hx =>
    lower a hx (wt ▸ piece w pos (by omega) a hx)
  omega

theorem misses (w : List (ℕ × ℕ)) (s q n : ℕ) (len : w.length = s+2)
    (wt : weight w = q) (pos : ∀ a ∈ w, 0 < a.1)
    (lower : ∀ a ∈ w, a.1 < q → a.2 < 2*a.1) (hi : 2*q ≤ n) :
    degree w + s ≠ n ∧ degree w + s + 1 ≠ n := by
  have h := tensor_bound w s q len wt pos lower
  omega

def select (x : ℚ → ℚ) : ℚ :=
  -13/3 * x 1 + 19/4 * x 2 - 7/3 * x 3 + 11/24 * x 4

theorem moments :
    select (· ^ 1) = 0 ∧ select (· ^ 2) = 1 ∧
    select (· ^ 3) = 0 ∧ select (· ^ 4) = 0 := by
  unfold select
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem polynomial (a b c d : ℚ) :
    select (fun x => a*x + b*x^2 + c*x^3 + d*x^4) = b := by
  unfold select
  ring

end BeilinsonSoule.BarWeights
