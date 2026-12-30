module

public import Research.HeightJacobian

/-! A single marked triangle in a homogeneous sextuple. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace BeilinsonSoule.Height

variable {F : Type*} [Field F]

def trace3 (a b c K : F) := a+b+c-K*(1/a+1/b+1/c)

theorem triangle_product (a b c K : F) (hk : K ≠ 0) :
    (a*b/K)*(a*c/K)*(b*c/K) = -1 ↔ (a*b*c)^2 = -K^3 := by
  rw [show (a*b/K)*(a*c/K)*(b*c/K) = (a*b*c)^2/K^3 by field_simp,
    div_eq_iff (pow_ne_zero _ hk),neg_one_mul]

theorem triangle_normal (x y r K : F) (hx : x ≠ 0) (hy : y ≠ 0) (hr : r ≠ 0)
    (e : r^2 = -K) :
    trace3 (r*x) (r/y) (-r*y/x) K = r * (3-ht x y) := by
  unfold trace3 ht
  rw [show K = -r^2 by rw [e,neg_neg]]
  field_simp
  ring

theorem triangle_trace (a b c K : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hk : K ≠ 0)
    (e : (a*b*c)^2 = -K^3) :
    trace3 a b c K = a*b*c/K * (3 - ht (K/(b*c)) (a*c/K)) := by
  have hp := mul_ne_zero (mul_ne_zero ha hb) hc
  have r : (a*b*c/K)^2 = -K := by rw [div_pow,e];field_simp
  have h := triangle_normal (K/(b*c)) (a*c/K) (a*b*c/K) K
      (div_ne_zero hk (mul_ne_zero hb hc)) (div_ne_zero (mul_ne_zero ha hc) hk)
      (div_ne_zero hp hk) r
  have x : a*b*c/K*(K/(b*c)) = a := by field_simp
  have y : a*b*c/K/(a*c/K) = b := by field_simp
  have z : -(a*b*c/K)*(a*c/K)/(K/(b*c)) = c := by
    field_simp
    linear_combination -e
  rwa [x,y,z] at h

theorem equal_height (a b c d e f K : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hk : K ≠ 0)
    (hp : a*b*c*(d*e*f) = K^3)
    (hs : a+b+c+d+e+f = K*(1/a+1/b+1/c+1/d+1/e+1/f))
    (hm : (a*b/K)*(a*c/K)*(b*c/K) = -1) :
    ht (K/(b*c)) (a*c/K) = ht (K/(e*f)) (d*f/K) := by
  have h := (triangle_product _ _ _ _ hk).mp hm
  have hn := mul_ne_zero (mul_ne_zero ha hb) hc
  have p : d*e*f = -(a*b*c) := by
    apply mul_left_cancel₀ hn
    rw [hp,mul_neg,← pow_two,h,neg_neg]
  have h' : (d*e*f)^2 = -K^3 := by rw [p,neg_sq,h]
  have z : trace3 a b c K + trace3 d e f K = 0 := by
    unfold trace3
    linear_combination hs
  rw [triangle_trace _ _ _ _ ha hb hc hk h,triangle_trace _ _ _ _ hd he hf hk h',p,neg_div] at z
  apply mul_left_cancel₀ (div_ne_zero hn hk)
  linear_combination -z

end BeilinsonSoule.Height
