module

public import Research.HeightJacobian

/-! A rational pair preserving the height, obtained by a tangent and two chords. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace BeilinsonSoule.Tripling

open BeilinsonSoule.Height

variable {F : Type*} [Field F]

def a (x y : F) := x^3*y+x^2*y+x*y^2-x*y-x-y^3
def b (x y : F) := x^3+x^2*y^3+x^2*y^2-x^2*y-x*y^2-y^2
def c (x y : F) := x^3*y^2+x^2*y^2-x^2*y-x^2-x*y^2+y^3
def d (x y : F) := x^3-x^2*y-x*y^3-x*y^2+x*y+y
def e (x y : F) := x^2-x*y+x+y^2+y+1
def g (x y : F) := x^2*y^2+x^2*y+x^2+x*y^2-x*y+y^2

def first (x y : F) := -(x*y)*e x y*d x y/(g x y*c x y)
def second (x y : F) := d x y*b x y/(a x y*c x y)

theorem identity1 (x y : F) :
    -(x*y)*e x y*d x y*a x y + d x y*b x y*g x y - g x y*a x y*c x y =
      -(x+y-1)*e x y*b x y*c x y := by
  unfold a b c d e g
  ring

theorem identity2 (x y : F) :
    -(x*y)*e x y*d x y*a x y*c x y + d x y*b x y*g x y*c x y +
        (x*y)*e x y*d x y*(d x y*b x y) =
      (x+y-x*y) * d x y^2*g x y*a x y := by
  unfold a b c d e g
  ring

section
variable (x y : F) (ha : a x y ≠ 0) (hc : c x y ≠ 0) (hg : g x y ≠ 0)

include ha hc hg in
theorem sum1 :
    first x y + second x y - 1 = -(x+y-1)*e x y*b x y/(g x y*a x y) := by
  unfold first second
  field_simp
  linear_combination identity1 x y

include ha hc hg in
theorem sum2 :
    first x y + second x y - first x y*second x y =
      (x+y-x*y)*d x y^2/c x y^2 := by
  unfold first second
  field_simp
  linear_combination identity2 x y

theorem fraction {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    ht u v = (u+v-1)*(u+v-u*v)/(u*v) := by
  unfold ht
  field_simp
  ring

theorem reciprocals (hx : x ≠ 0) (hy : y ≠ 0) :
    a x⁻¹ y⁻¹ = -(b x y)/(x^3*y^3) ∧ b x⁻¹ y⁻¹ = -(a x y)/(x^3*y^3) ∧
    c x⁻¹ y⁻¹ = d x y/(x^3*y^3) ∧ d x⁻¹ y⁻¹ = c x y/(x^3*y^3) ∧
    e x⁻¹ y⁻¹ = g x y/(x^2*y^2) ∧ g x⁻¹ y⁻¹ = e x y/(x^2*y^2) := by
  unfold a b c d e g
  repeat' first | constructor | (field_simp;ring)

theorem inverted (hx : x ≠ 0) (hy : y ≠ 0) :
    first x⁻¹ y⁻¹ = (first x y)⁻¹ ∧ second x⁻¹ y⁻¹ = (second x y)⁻¹ := by
  obtain ⟨aa,bb,cc,dd,ee,gg⟩ := reciprocals x y hx hy
  unfold first second
  rw [aa,bb,cc,dd,ee,gg]
  constructor <;> simp only [div_eq_mul_inv, mul_inv, inv_inv,inv_neg,
    neg_mul,mul_neg,neg_neg] <;> field_simp

include ha hc hg in
theorem preserves (hx : x ≠ 0) (hy : y ≠ 0) (hb : b x y ≠ 0) (hd : d x y ≠ 0)
    (he : e x y ≠ 0) : ht (first x y) (second x y) = ht x y := by
  have p : first x y ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hx hy)) he) hd)
      (mul_ne_zero hg hc)
  have q : second x y ≠ 0 := div_ne_zero (mul_ne_zero hd hb) (mul_ne_zero ha hc)
  rw [fraction p q, sum1 x y ha hc hg, sum2 x y ha hc hg, fraction hx hy]
  unfold first second
  field_simp

end

def r (x : F) := x^2-x+1
def n (x : F) := x^3-3*x+1
def m (x : F) := x^3-3*x^2+1
def phi (x : F) := 3*x*(x-1)/n x

theorem specialize (x : F) :
    a x (1-x) = -(r x)^2 ∧ b x (1-x) = -(r x)*m x ∧
    c x (1-x) = r x*n x ∧ d x (1-x) = (r x)^2 ∧
    e x (1-x) = 3*r x ∧ g x (1-x) = (r x)^2 := by
  unfold a b c d e g r m n
  repeat' first | constructor | ring

theorem endpoint (x : F) (hr : r x ≠ 0) (hn : n x ≠ 0) :
    first x (1-x) = phi x ∧ second x (1-x) = 1-phi x := by
  obtain ⟨aa,bb,cc,dd,ee,gg⟩ := specialize x
  unfold first second phi
  rw [aa,bb,cc,dd,ee,gg]
  constructor
  · field_simp;ring
  · field_simp
    unfold m n
    ring

end BeilinsonSoule.Tripling
