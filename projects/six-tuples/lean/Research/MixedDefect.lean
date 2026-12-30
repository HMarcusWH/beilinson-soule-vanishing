module

public import Research.SixLabels

/-! The mixed permutation on five multiplicative coordinates. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace BeilinsonSoule.MixedDefect

open BeilinsonSoule.SixLabels

variable {k : Type} [Field k]

def H (x y : k) := 1/x + 1/y - 1
def height (x y : k) := (x+y-1)*H x y

theorem product (x y : k) (hx : x ≠ 0) (hy : y ≠ 0) :
    (1-x)*(1-1/y)*(1+y/x) + 1 = height x y := by
  unfold height H
  field_simp
  ring

theorem exchange (x y : k) : height x y = height y x := by
  unfold height H
  ring

theorem frame_inv (x y : k) (hx : x ≠ 0) (hy : y ≠ 0) :
    height (1/x) (-y/x) = height x y := by
  unfold height H
  field_simp
  ring

theorem mixed (x y t z : k) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0) :
    col (-t) x (x/y) (-y) (x*z) (-x*t/z) =
    x^2*t*(height x y-height t z) := by
  unfold col height H
  field_simp
  ring

theorem equation (x y t z : k) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0)
    (h : col (-t) x (x/y) (-y) (x*z) (-x*t/z) = 0) :
    height x y = height t z := by
  rw [mixed x y t z hx hy ht hz] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero _ hx) ht))

def det (u c a b e f : k) := (a-b)*e*f-(u*f+c*e)*a*b

theorem compatibility (p q r u c a b e f : k) (h1 : p*a = q*b)
    (h2 : u*(p*a) = r*e) (h3 : c*(p*a) = (q-p-r)*f) :
    p * det u c a b e f = 0 := by
  unfold det
  linear_combination e*f*h1 - b*f*h2 - b*e*h3

theorem force (u v c d w : k) (hu : u ≠ 0) (hc : c ≠ 0)
    (h1 : height u c = height v d)
    (h2 : height u c = height (v/u) (w/u))
    (h3 : height u c = height (d/c) (-w/c))
    (hd : det u c (H u c) (H v d) (H (v/u) (w/u)) (H (d/c) (-w/c)) ≠ 0) :
    u+c-1 = 0 := by
  unfold height at h1 h2 h3
  have t2 : u*((u+c-1)*H u c) = (v+w-u)*H (v/u) (w/u) := by
    rw [h2, ← mul_assoc]
    congr 1
    field_simp
  have t3 : c*((u+c-1)*H u c) =
      ((v+d-1)-(u+c-1)-(v+w-u))*H (d/c) (-w/c) := by
    rw [h3, ← mul_assoc]
    congr 1
    field_simp
    ring
  exact (mul_eq_zero.mp (compatibility _ _ _ _ _ _ _ _ _ h1 t2 t3)).resolve_right hd

theorem endpoint (u v : k)
    (hu : u ≠ 0) (hv : v ≠ 0) (hc : 1-u ≠ 0) (hd : 1-v ≠ 0)
    (hw : u-v ≠ 0) (hvm : v-1 ≠ 0) :
    det u (1-u) (H u (1-u)) (H v (1-v)) (H (v/u) ((u-v)/u))
      (H ((1-v)/(1-u)) (-(u-v)/(1-u))) =
     -((u-v-1)*(u-v+1)*(u+v-1))/(v*(u-v)*(v-1)) := by
  unfold det H
  field_simp
  ring

theorem impossible (σ : k →+* k) (u v c d w : k) (hu : u ≠ 0) (hc : c ≠ 0)
    (uodd : σ u = u⁻¹) (codd : σ c = c⁻¹)
    (h1 : height u c = height v d)
    (h2 : height u c = height (v/u) (w/u))
    (h3 : height u c = height (d/c) (-w/c))
    (hd : det u c (H u c) (H v d) (H (v/u) (w/u)) (H (d/c) (-w/c)) ≠ 0)
    (ha : H u c ≠ 0) : False := by
  have h := force _ _ _ _ _ hu hc h1 h2 h3 hd
  have h' := congrArg σ h
  rw [map_sub,map_add,map_one,map_zero,uodd,codd] at h'
  exact ha (by simpa only [H,one_div] using h')

end BeilinsonSoule.MixedDefect
