module

public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Group.Defs

/-!
The derivative calculation in §5 of FREE-PATHS.md. Each letter contributes a
factor and a cut into two factors whose product is the derivative. This lets
the same statement cover either orientation in (8).
-/

@[expose] public section

namespace BeilinsonSoule.CyclicCuts

variable {A M α : Type*} [Ring A] [AddCommGroup M]

structure Skew (A M : Type*) [Ring A] [AddCommGroup M] where
  val : A → A → M
  add : ∀ a b c, val a (b + c) = val a b + val a c
  skew : ∀ a b, val a b = -val b a
  rule : ∀ a b c, val (a*b) c = val a (b*c) + val b (c*a)

structure Letter (A : Type*) where
  value : A
  left : A
  right : A

variable (f : α → Letter A) (s : Skew A M)

theorem Skew.nil (a : A) : s.val a 0 = 0 := by
  have h := s.add a 0 0
  rw [zero_add] at h
  exact (add_left_cancel (show s.val a 0 + s.val a 0 = s.val a 0 + 0 from
    h.symm.trans (add_zero _).symm))

def ev : List α → A
  | [] => 1
  | a :: w => (f a).value * ev w

def dif : List α → A
  | [] => 0
  | a :: w => (f a).left * (f a).right * ev f w + (f a).value * dif w

/-- Prefix and suffix are multiplied on the outside of a cut. -/
def cuts (p : A) : List α → A → M
  | [], _ => 0
  | a :: w, q =>
    s.val (p * (f a).left) ((f a).right * ev f w * q) +
      cuts (p * (f a).value) w q

@[simp] theorem ev_append (u v : List α) : ev f (u ++ v) = ev f u * ev f v := by
  induction u <;> simp [ev, *, mul_assoc]

theorem cuts_append (u v : List α) (p q : A) :
    cuts f s p (u ++ v) q =
      cuts f s p u (ev f v * q) + cuts f s (p * ev f u) v q := by
  induction u generalizing p with
  | nil => simp [cuts, ev]
  | cons a u ih =>
    simp [cuts, ih, ev, mul_assoc, add_assoc]

/-- Passing the left factor around the cutting position contributes
exactly its pairing against the derivative of the middle product. -/
theorem move (u : List α) (x p q : A) :
    cuts f s (x*p) u q =
      s.val x (p * dif f u * q) + cuts f s p u (q*x) := by
  induction u generalizing p with
  | nil => simp [cuts, dif, s.nil]
  | cons a u ih =>
    rw [cuts, cuts, mul_assoc x p, mul_assoc x p, s.rule, ih]
    simp only [dif, mul_add, add_mul, s.add, mul_assoc]
    abel

def integral (w : List α) := cuts f s 1 w 1

/-- The pointwise identity before integrating the polynomial parameter. -/
theorem derivative (u v : List α) :
    integral f s (u ++ v) - integral f s (v ++ u) =
      s.val (ev f u) (dif f v) + s.val (dif f u) (ev f v) := by
  have g (a b : List α) :
      integral f s (a ++ b) =
        cuts f s 1 a (ev f b) + (s.val (ev f a) (dif f b) + cuts f s 1 b (ev f a)) := by
    have h := move f s b (ev f a) 1 1
    rw [integral, cuts_append]
    simpa only [one_mul, mul_one] using congrArg (cuts f s 1 a (ev f b) + ·) h
  rw [g, g v, s.skew (dif f u)]
  abel

end BeilinsonSoule.CyclicCuts
