module

public import Research.SixLabels

/-! The reciprocal polynomial and the common value at a root. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace BeilinsonSoule.ReciprocalSix

open BeilinsonSoule.SixLabels

variable {k : Type} [Field k]

def poly (a b c A B C t : k) :=
  (t^2-a*t+A)*(t^2-b*t+B)*(t^2-c*t+C)

def mirror (a b c A B C K t : k) :=
  (K^2-K*a*t+A*t^2)*(K^2-K*b*t+B*t^2)*(K^2-K*c*t+C*t^2)

def diff (a b c A B C K : k) :=
  K*(A+B+C+a*b+b*c+c*a) - (A*B+B*C+C*A+a*b*C+b*c*A+c*a*B)

theorem identity (a b c A B C K t : k)
    (hp : A*B*C = K^3)
    (hs : a*B*C+b*C*A+c*A*B = K^2*(a+b+c)) :
    mirror a b c A B C K t - K^3*poly a b c A B C t =
    K^2*t^2*(K-t^2)*diff a b c A B C K := by
  unfold mirror poly diff
  linear_combination (t^6-K^3)*hp + (K^3*t-K*t^5)*hs

theorem at_one (a b c A B C : k)
    (hp : A*B*C = 1)
    (hs : a*B*C+b*C*A+c*A*B = a+b+c) (t : k) :
    mirror a b c A B C 1 t - poly a b c A B C t =
    t^2*(1-t^2)*diff a b c A B C 1 := by
  simpa using identity a b c A B C 1 t (by simpa) (by simpa)

theorem at_root (x y z w r s K : k) :
    poly (x+y) (z+w) (r+s) (x*y) (z*w) (r*s) x = 0 ∧
    mirror (x+y) (z+w) (r+s) (x*y) (z*w) (r*s) K x =
    (K-x^2)*(K-x*y)*(K-x*z)*(K-x*w)*(K-x*r)*(K-x*s) := by
  unfold poly mirror
  constructor <;> ring

theorem trace (x y z w r s K : k) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (hw : w ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hprod : x*y*(z*w)*(r*s) = K^3)
    (h : residual x y z w r s K = 0) :
    (x+y)*(z*w)*(r*s)+(z+w)*(r*s)*(x*y)+(r+s)*(x*y)*(z*w) =
    K^2*((x+y)+(z+w)+(r+s)) := by
  have ee : (x+y)*(z*w)*(r*s)+(z+w)*(r*s)*(x*y)+(r+s)*(x*y)*(z*w) =
      (x*y*(z*w)*(r*s))*(1/x+1/y+1/z+1/w+1/r+1/s) := by
    field_simp
    ring
  rw [ee,hprod]
  unfold residual at h
  linear_combination -K^2*h

theorem common_value (x y z w r s K : k)
    (hp : x*y*(z*w)*(r*s) = K^3)
    (ht : (x+y)*(z*w)*(r*s)+(z+w)*(r*s)*(x*y)+(r+s)*(x*y)*(z*w) =
      K^2*((x+y)+(z+w)+(r+s))) (hne : K ≠ x^2) :
    (K-x*y)*(K-x*z)*(K-x*w)*(K-x*r)*(K-x*s) =
    K^2*x^2*diff (x+y) (z+w) (r+s) (x*y) (z*w) (r*s) K := by
  obtain ⟨h0,h1⟩ := at_root x y z w r s K
  have e := identity _ _ _ _ _ _ _ x hp ht
  rw [h0,mul_zero,sub_zero,h1] at e
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination e

theorem fixed_log {V : Type} [AddCommGroup V] (L : k → V)
    (log : ∀ x y, x ≠ 0 → y ≠ 0 → L (x*y) = L x + L y)
    (x K : k) (hx : x ≠ 0) (he : K = x^2) : L x + L x - L K = 0 := by
  rw [he,sq,log _ _ hx hx,sub_self]

end BeilinsonSoule.ReciprocalSix
