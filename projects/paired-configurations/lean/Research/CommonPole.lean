module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Changing the common pole. The first four identities concern the raw
numerators. The last ones use inversion of labels and linearity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.CommonPole

variable {k V : Type} [Field k] [AddCommGroup V]

def line (u U t z : k) := (1-z)*u+t*z*U

def den (t z : k) := line 1 1 t z

theorem endpoints (u U t : k) (ht : t ≠ 0) :
    line u U t 0 / den t 0 = u ∧ line u U t 1 / den t 1 = U := by
  simp [line,den,ht]

theorem complement (u U t z : k) :
    den t z - line u U t z = line (1-u) (1-U) t z := by
  unfold den line
  ring

theorem subtract (u U v W t z : k) :
    line u U t z - line v W t z = line (u-v) (U-W) t z := by
  unfold line
  ring

theorem factor (u U v W t z : k) :
    line u U t z * line (1-v) (1-W) t z -
      line v W t z * line (1-u) (1-U) t z =
      den t z * line (u-v) (U-W) t z := by
  unfold den line
  ring

theorem normalize (u U t z : k) (h : u ≠ 0) :
    line u U t z = u * den (t*(U/u)) z := by
  unfold den line
  field_simp

theorem invert (t z : k) (ht : t ≠ 0) :
    den t (1-z) = t * den t⁻¹ z := by
  unfold den line
  field_simp
  ring

theorem ratio (a b c d t : k) (ht : t ≠ 0) :
    ((t*a)*(t*c))/((t*b)*(t*d)) = a*c/(b*d) := by
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
    _ = (t*t⁻¹)*(t*t⁻¹)*(a*c*(d⁻¹*b⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht,one_mul,one_mul]

theorem ratio_cancel (a b c : k) (ha : a ≠ 0) (hb : b ≠ 0) :
    (c/a)/(b/a) = c/b := by field_simp

def edge (f : k → V) (x y : k) := f (x/y)

theorem triangle (f : k → V) (h : ∀ t, f t⁻¹ = -f t) (a b c : k) :
    f (c/a) - f (b/a) - f (c/b) = edge f a b - edge f a c + edge f b c := by
  unfold edge
  rw [show c/a = (a/c)⁻¹ by simp,show b/a = (a/b)⁻¹ by simp,
    show c/b = (b/c)⁻¹ by simp,h,h,h]
  abel

theorem cocycle (f : k → V) (a b c d : k) :
    (edge f b c - edge f b d + edge f c d)
    - (edge f a c - edge f a d + edge f c d)
    + (edge f a b - edge f a d + edge f b d)
    - (edge f a b - edge f a c + edge f b c) = 0 := by abel

theorem cancel_third (f : k → V) (a b c : k)
    (h : edge f a c = 0) (g : edge f b c = 0) :
    edge f a b - edge f a c + edge f b c = edge f a b := by rw [h,g,sub_zero,add_zero]

theorem cancel_first (f : k → V) (a b c : k)
    (h : edge f a b = 0) (g : edge f a c = 0) :
    edge f a b - edge f a c + edge f b c = edge f b c := by rw [h,g,sub_zero,zero_add]

end BeilinsonSoule.CommonPole
