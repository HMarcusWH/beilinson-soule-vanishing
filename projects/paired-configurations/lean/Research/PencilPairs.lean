module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! The involution attached to a pencil of pairs on the projective line. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.PencilPairs

variable {k : Type} [Field k]

def p (a b c d : k) := b*d-a*c
def q (a b c d : k) := a*c*(b+d)-b*d*(a+c)
def r (a b c d : k) := b+d-a-c

def graph (a b c d z w : k) : Prop :=
  r a b c d * (z*w) - p a b c d * (z+w) = q a b c d

theorem symmetry (a b c d z w : k) (h : graph a b c d z w) :
    graph a b c d w z := by simpa only [graph,mul_comm w z,add_comm w z] using h

theorem first (a b c d : k) : graph a b c d a c := by
  unfold graph p q r
  ring

theorem second (a b c d : k) : graph a b c d b d := by
  unfold graph p q r
  ring

theorem determinant (a b c d : k) :
    (p a b c d)^2+q a b c d*r a b c d = (a-b)*(a-d)*(c-b)*(c-d) := by
  unfold p q r
  ring

theorem partner (a b c d z w : k) (h : graph a b c d z w) :
    (r a b c d*z-p a b c d)*w = p a b c d*z+q a b c d := by
  unfold graph at h
  linear_combination h

theorem unique (a b c d z w u : k) (h : graph a b c d z w)
    (g : graph a b c d z u) (hn : r a b c d*z-p a b c d ≠ 0) : w = u :=
  mul_left_cancel₀ hn ((partner a b c d z w h).trans (partner a b c d z u g).symm)

theorem top (a b c d t : k) :
    a*(t-b)*(d-c)-d*(t-c)*(a-b) = p a b c d*t + q a b c d := by
  unfold p q
  ring

theorem bottom (a b c d t : k) :
    (t-b)*(d-c)-(t-c)*(a-b) = r a b c d*t-p a b c d := by
  unfold r p
  ring

theorem bridge (a b c d t f u v : k)
    (hu : (a-b)*u=t-b) (hv : (d-c)*v=t-c)
    (hf : (u-v)*f=a*u-d*v) : graph a b c d t f := by
  have h : (r a b c d*t-p a b c d)*f = p a b c d*t + q a b c d := by
    rw [← bottom,← top,← hu,← hv]
    linear_combination (a-b)*(d-c)*hf
  unfold graph
  linear_combination h

theorem reconstruct (a b c d t f : k) (hab : a-b ≠ 0) (hdc : d-c ≠ 0)
    (h : graph a b c d t f) :
    ((t-b)/(a-b)-(t-c)/(d-c))*f = a*((t-b)/(a-b))-d*((t-c)/(d-c)) := by
  have e := partner a b c d t f h
  rw [← bottom,← top] at e
  apply mul_left_cancel₀ (mul_ne_zero hab hdc)
  calc
    _ = ((t-b)*(d-c)-(t-c)*(a-b))*f := by field_simp
    _ = a*(t-b)*(d-c)-d*(t-c)*(a-b) := e
    _ = _ := by field_simp

theorem scale (a b c d z w h : k) (e : graph a b c d z w) :
    graph (h*a) (h*b) (h*c) (h*d) (h*z) (h*w) := by
  unfold graph p q r at *
  linear_combination h^3*e

end BeilinsonSoule.PencilPairs
