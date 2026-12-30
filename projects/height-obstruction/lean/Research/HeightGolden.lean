module

public import Research.HeightJacobian

/-! The two independent changes of frame at a complementary pair. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace BeilinsonSoule.Golden
open BeilinsonSoule.Height

variable {F : Type*} [Field F]

def compat (x y : F) := (x-y-1)*(x-y+1)*(x+y-1)
def gold (x : F) := x^2+x-1
def both (x : F) := gold x * gold (1-x)

theorem invert (x : F) (hx : x ≠ 0) (hy : 1-x ≠ 0) :
    compat (1/x) (1/(1-x)) * (x^3*(x-1)^3) = both x * (x^2-x+1) := by
  unfold compat both gold
  field_simp
  ring

theorem clear (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    compat (a/b) (c/d) * (d^3*b^3) =
       (a*d-c*b-b*d)*(a*d-c*b+b*d)*(a*d+c*b-b*d) := by
  unfold compat
  field_simp

theorem change (x : F) (hy : 1-x ≠ 0) (hd : 1-2*x ≠ 0) :
    compat ((1-x)/(1-2*x)) (1/(1-x)) * ((x-1)^3*(2*x-1)^3) =
      both x * (3*x^2-3*x+1) := by
  rw [show (x-1)^3*(2*x-1)^3 = (1-x)^3*(1-2*x)^3 by ring,
      clear _ _ _ _ hd hy]
  unfold both gold
  ring

theorem force (x : F) (hx : x ≠ 0) (hy : 1-x ≠ 0) (hd : 1-2*x ≠ 0)
    (hi : compat (1/x) (1/(1-x)) = 0)
    (hc : compat ((1-x)/(1-2*x)) (1/(1-x)) = 0) :
    gold x = 0 ∨ gold (1-x) = 0 := by
  have a := invert x hx hy
  have b := change x hy hd
  rw [hi,zero_mul] at a
  rw [hc,zero_mul] at b
  have e : both x * 2 = 0 := by linear_combination b - 3*a
  by_cases z : both x = 0
  · exact mul_eq_zero.mp z
  have h2 := (mul_eq_zero.mp e).resolve_left z
  have hh := (mul_eq_zero.mp a.symm).resolve_left z
  left
  unfold gold
  linear_combination hh + (x-1)*h2

theorem pair (x y : F) (h : x+y=1) (g : gold x=0) :
    y = x^2 ∧ 1-y = x ∧ x-y = x^3 := by
  unfold gold at g
  refine ⟨?_,?_,?_⟩
  · linear_combination h - g
  · linear_combination -h
  · linear_combination -h + (1-x)*g

theorem simultaneous (t : F) (h : t ≠ 0) :
    ht (t*t/(t^2*t^2)) (-(t^3)/(t^2*t^2)) = ht t (t^2) ∧
    ht (t/t^2) (-(t^3)/t^2) = ht t (t^2) ∧
    ht (t^2/t) (t^3/t) = ht t (t^2) ∧ ht (t^2) t = ht t (t^2) := by
  unfold ht
  refine ⟨?_,?_,?_,?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp
  · ring

theorem open_factors (x y : F)
    (p : (x^2-2*x*y+y)*(x*y-x+y)*(x*y-2*y+1) = 0) :
    (1-2*x)*y = -x^2 ∨ (x+1)*y = x ∨ (x-2)*y = -1 := by
  rcases mul_eq_zero.mp p with h|h
  · rcases mul_eq_zero.mp h with e|e
    · left;linear_combination e
    · right;left;linear_combination e
  · right;right;linear_combination h

end BeilinsonSoule.Golden
