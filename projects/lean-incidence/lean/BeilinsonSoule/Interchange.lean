module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.Abel

/-!
Comparison of the logarithm defects on a subdivided rectangle.
Only identities on the finitely many faces named below are assumed.
The realization of a general rectangle by admissible elliptic data
and the passage from a dense open to the full group use written proofs.
-/

@[expose] public section

namespace BeilinsonSoule.Interchange

variable {G A : Type*} [CommGroup G] [AddCommGroup A]

abbrev Label (G A : Type*) := G × A

def join (h : G → G → A) (a b : Label G A) : Label G A :=
  (a.1 * b.1, a.2 + b.2 - h a.1 b.1)

def Cocycle (h : G → G → A) : Prop :=
  ∀ r s t, h r s + h (r*s) t = h s t + h r (s*t)

theorem assoc {h : G → G → A} (hc : Cocycle h) (a b c : Label G A) :
    join h (join h a b) c = join h a (join h b c) := by
  apply Prod.ext
  · exact mul_assoc _ _ _
  · simp only [join]
    have he := hc a.1 b.1 c.1
    rw [show h (a.1*b.1) c.1 = h b.1 c.1 + h a.1 (b.1*c.1) - h a.1 b.1 by
          rw [← he]; abel]
    abel

theorem cancel_left {h : G → G → A} {a b c : Label G A}
    (e : join h a b = join h a c) : b = c := by
  have x : a.1 * b.1 = a.1 * c.1 := congrArg Prod.fst e
  have he := mul_left_cancel x
  have y : a.2 + b.2 - h a.1 b.1 = a.2 + c.2 - h a.1 c.1 := congrArg Prod.snd e
  rw [he] at y
  exact Prod.ext he (add_left_cancel (sub_left_inj.mp y))

theorem cancel_right {h : G → G → A} {a b c : Label G A}
    (e : join h b a = join h c a) : b = c := by
  have x : b.1 * a.1 = c.1 * a.1 := congrArg Prod.fst e
  have he := mul_right_cancel x
  have y : b.2 + a.2 - h b.1 a.1 = c.2 + a.2 - h c.1 a.1 := congrArg Prod.snd e
  rw [he] at y
  exact Prod.ext he (add_right_cancel (sub_left_inj.mp y))

theorem interchange {h : G → G → A} (hc : Cocycle h) {a b c d : Label G A}
    (e : join h (join h a b) (join h c d) = join h (join h a c) (join h b d)) :
    h b.1 c.1 = h c.1 b.1 := by
  rw [assoc hc, assoc hc a c, ← assoc hc b c, ← assoc hc c b] at e
  have he : join h b c = join h c b := cancel_right (cancel_left e)
  have f : b.2 + c.2 - h b.1 c.1 = c.2 + b.2 - h c.1 b.1 := congrArg Prod.snd he
  rw [add_comm c.2 b.2] at f
  exact sub_right_inj.mp f

/-- Subdivide the square of sides y+v,z+u with base p.
The y,z corner is read first in both decompositions. -/
theorem rectangle {T : Type*} [AddCommGroup T] {h : G → G → A} (hc : Cocycle h)
    (F : T → T → T → Label G A) (p y z u v : T)
    (outer₁ : F p (y+v) (z+u) = join h (F p y (z+u)) (F (p-y) v (z+u)))
    (outer₂ : F p (y+v) (z+u) = join h (F p (y+v) z) (F (p-z) (y+v) u))
    (top : F p y (z+u) = join h (F p y z) (F (p-z) y u))
    (bottom : F (p-y) v (z+u) = join h (F (p-y) v z) (F (p-y-z) v u))
    (left : F p (y+v) z = join h (F p y z) (F (p-y) v z))
    (right : F (p-z) (y+v) u = join h (F (p-z) y u) (F (p-z-y) v u)) :
    h (F (p-z) y u).1 (F (p-y) v z).1 = h (F (p-y) v z).1 (F (p-z) y u).1 := by
  have e := outer₁.symm.trans outer₂
  rw [top, bottom, left, right, show p-z-y = p-y-z by abel] at e
  exact interchange hc e

/-- The commutator is additive in the left input. -/
theorem skew_mul {h : G → G → A} (hc : Cocycle h) (x y z : G) :
    h (x*y) z - h z (x*y) = (h x z - h z x) + (h y z - h z y) := by
  have h₁ := hc x y z
  have h₂ := hc z x y
  have h₃ := hc x z y
  rw [mul_comm z x] at h₂
  rw [mul_comm z y] at h₃
  rw [show h (x*y) z = h y z + h x (y*z) - h x y by rw [← h₁]; abel,
      show h z (x*y) = h z x + h (x*z) y - h x y by rw [h₂]; abel,
      show h x (y*z) = h x z + h (x*z) y - h z y by rw [h₃]; abel]
  abel

end BeilinsonSoule.Interchange

#print axioms BeilinsonSoule.Interchange.rectangle
#print axioms BeilinsonSoule.Interchange.skew_mul
