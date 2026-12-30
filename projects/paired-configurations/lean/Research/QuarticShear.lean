module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Local rewrite rules for a function symmetric in its four arguments.
Only the indicated instances of each rule are needed. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.QuarticShear

variable {k V : Type} [Field k] [AddCommGroup V]

def frame (F : k → k → k → k → V) (x y c d : k) : Prop :=
  F x y c d = -F x⁻¹ (x*y) (c*d) d⁻¹

def flip (F : k → k → k → k → V) (x y c d : k) : Prop :=
  F x y c d = F (-x) (-y) (-c) (-d)

def pair (F : k → k → k → k → V) (x y c d : k) : Prop :=
  F x y c d = F (-x) (-y) c d

theorem two_signs (F : k → k → k → k → V) (x y c d : k)
    (a : frame F x y c d) (b : frame F (-x) y c (-d))
    (h : flip F x⁻¹ (x*y) (c*d) d⁻¹) : F x y c d = F (-x) y c (-d) := by
  unfold frame at a b
  unfold flip at h
  rw [a,b,h]
  simp

theorem one_sign (F : k → k → k → k → V) (x y c d : k)
    (a : frame F x y c d) (b : frame F (-x) y c d)
    (h : pair F x⁻¹ (x*y) (c*d) d⁻¹) : F x y c d = F (-x) y c d := by
  unfold frame at a b
  unfold pair at h
  rw [a,b,h]
  simp

theorem reflect (F : k → k → k → k → V) (x y c d : k) (hx : x ≠ 0) (hd : d ≠ 0)
    (s : ∀ a b e f, F a b e f = F b a e f)
    (a : frame F x y c d) (b : frame F (x*y) x⁻¹ (c*d) d⁻¹) :
    F x y c d = F (x*y)⁻¹ y c d := by
  unfold frame at a b
  rw [a,s x⁻¹,b,neg_neg,inv_inv]
  rw [show (x*y)*x⁻¹=y by field_simp,show (c*d)*d⁻¹=c by field_simp]

omit [AddCommGroup V] in
theorem shear (f : k → V) (x y z : k)
    (a : f x = f (x*y)⁻¹) (b : f (x*y)⁻¹ = f ((x*y)⁻¹*z)⁻¹) :
    f x = f (x*y/z) := by
  rw [a,b,show ((x*y)⁻¹*z)⁻¹=x*y/z by simp [div_eq_mul_inv,mul_comm]]

omit [AddCommGroup V] in
theorem cube (F : k → k → V) (x y z : k) (hz : z ≠ 0)
    (a : F x z = F (x*y/z) z) (b : F (x*y/z) z = F (x*y/z) (z*y)⁻¹)
    (c : F (x*y/z) (z*y)⁻¹ = F (x*y/z*y/(z*y)⁻¹) (z*y)⁻¹)
    (d : F (x*y^3) (z*y)⁻¹ = F (x*y^3) z) : F x z = F (x*y^3) z := by
  rw [a,b,c,show x*y/z*y/(z*y)⁻¹=x*y^3 by rw [div_inv_eq_mul]; field_simp,d]

theorem uniform {A : Type} (F : k → A) (x : k) (s : ℕ) (u : k)
    (e : ∀ y, F y = F (y*u)) : F x = F (x*u^s) := by
  induction s with
  | zero => simp
  | succ n ih => rw [pow_succ,← mul_assoc,← e (x*u^n),← ih]

end BeilinsonSoule.QuarticShear
