module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Abel

/-!
Coordinate computations in TRAPEZOIDS.md. A direction is represented by
the pair (u,1) up to scalar. We start with the signed opposite-edge
expansion of the direction cochain. The comparison with projective
homology and existence of a primitive are not assumptions or conclusions
of the coordinate calculation.
-/

@[expose] public section

namespace BeilinsonSoule.Trapezoid

variable {F A : Type*} [Field F] [AddCommGroup A]

def rq (z t : F) : F := (1 + t ^ 2 - z ^ 2) / (2*z)

def num (x y z : F) : F :=
  (1 + x ^ 2 + y ^ 2 + z ^ 2) ^ 2 -
    4 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)

def Q (x y z : F) : F := num x y z / (8*x*y*z)

/-- Discriminant of the equation for equal heights after inversion. -/
theorem equal_height (u v a b : F) :
    (2*(a*v-b*u))^2 - 4*(b-a)*(b*(u^2+a^2)-a*(v^2+b^2)) =
    4*a*b*((u-v)^2+(a-b)^2) := by
  ring

def plusDir (a b : F) : F := (a*b-1)/(a+b)

def minusDir (a b : F) : F := (1+a*b)/(b-a)

def ratioDir (a b c d : F) : F :=
  ((a*b-1)*(c*d-1) + (a+b)*(c+d)) /
    ((a+b)*(c*d-1)-(c+d)*(a*b-1))

theorem ratio (x y z : F) :
    ratioDir (x-y-z) (-x+y-z) (x+y-z) (-x-y-z) = Q x y z := by
  unfold ratioDir Q num
  congr 1 <;> ring

def edge (h : F → A) (a b c d : F) : A :=
  2 • (h a + h b - h c - h d) +
  (h (minusDir c a) + h (minusDir c b) +
   h (minusDir d a) + h (minusDir d b) +
   h (plusDir c d) - h (plusDir a b)) +
  h (ratioDir a b c d)

def cyclic (h : F → A) (x y z : F) : A :=
  h (rq z (x+y)) - h (rq z (x-y))

def cube (h : F → A) (x y z : F) : A :=
    h (x+y+z) - h (x+y-z) - h (x-y+z) + h (x-y-z)
  - h (-x+y+z) + h (-x+y-z) + h (-x-y+z) - h (-x-y-z)

/-- This is the formula away from the zero coordinates. -/
def moment (h : F → A) (x y z : F) : A :=
  h (Q x y z) + (cyclic h x y z + cyclic h y z x + cyclic h z x y) +
    cube h x y z

theorem cube_odd (h : F → A) (odd : ∀ t, h (-t) = -h t) (x y z : F) :
    cube h x y z = 2 • (h (x-y-z) + h (-x+y-z) - h (x+y-z) - h (-x-y-z)) := by
  unfold cube
  rw [show x+y+z = -(-x-y-z) by ring, odd,
      show x-y+z = -(-x+y-z) by ring, odd,
      show -x+y+z = -(x-y-z) by ring, odd,
      show -x-y+z = -(x+y-z) by ring, odd]
  abel

theorem edge_moment (h : F → A) (odd : ∀ t, h (-t) = -h t) (x y z : F) :
    edge h (x-y-z) (-x+y-z) (x+y-z) (-x-y-z) = moment h x y z := by
  have neg (u v w : F) :
      minusDir (u+v-w) (u-v-w) = -rq v (w-u) := by
    unfold minusDir rq
    rw [← div_neg_eq_neg_div]
    congr 1 <;> ring
  have pos (u v w : F) :
      minusDir (-u-v-w) (u-v-w) = rq u (v+w) := by
    unfold minusDir rq
    congr 1 <;> ring
  have plus (u v w : F) :
      plusDir (u+v-w) (-u-v-w) = rq w (u+v) := by
    unfold plusDir rq
    rw [show (u+v-w) + (-u-v-w) = -(2*w) by ring,
      div_neg_eq_neg_div, ← neg_div]
    congr 1
    ring
  have n₂ : minusDir (x+y-z) (-x+y-z) = -rq x (y-z) := by
    unfold minusDir rq
    rw [← div_neg_eq_neg_div]
    congr 1 <;> ring
  have p₂ : minusDir (-x-y-z) (-x+y-z) = rq y (z+x) := by
    unfold minusDir rq
    congr 1 <;> ring
  have l₂ : plusDir (x-y-z) (-x+y-z) = rq z (x-y) := by
    convert plus x (-y) z using 1 <;> ring_nf
  unfold edge moment cyclic
  rw [ratio, cube_odd h odd, neg, odd, n₂, odd, pos, p₂, plus, l₂]
  abel

theorem quartic (x y z : F) :
    num x y z = (z^2-x^2)^2 + 2*(x^2+z^2)*(1-y^2) + (1+y^2)^2 := by
  unfold num
  ring

def scale (x y z : F) : F := (1+y^2)/(z^2-x^2)

theorem numer_scale (x y z : F) (e : z^2-x^2 ≠ 0) :
    num (scale x y z * x) y (scale x y z * z) =
    scale x y z ^ 2 * num x y z := by
  rw [quartic, quartic]
  have hs : scale x y z * (z^2-x^2) = 1+y^2 := div_mul_cancel₀ _ e
  generalize scale x y z = t at *
  calc
    _ = t^2*(t*(z^2-x^2))^2 + t^2*(2*(x^2+z^2)*(1-y^2)) + (1+y^2)^2 := by ring
    _ = t^2*(1+y^2)^2 + t^2*(2*(x^2+z^2)*(1-y^2)) + (t*(z^2-x^2))^2 := by rw [hs]
    _ = _ := by ring

theorem q_scale (x y z : F) (e : z^2-x^2 ≠ 0) (h : 1+y^2 ≠ 0) :
    Q (scale x y z * x) y (scale x y z * z) = Q x y z := by
  have ht : scale x y z ≠ 0 := div_ne_zero h e
  unfold Q
  rw [numer_scale _ _ _ e,
    show 8*(scale x y z*x)*y*(scale x y z*z) =
      scale x y z ^ 2 * (8*x*y*z) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ ht)]

theorem involution (x y z : F) (e : z^2-x^2 ≠ 0) (h : 1+y^2 ≠ 0) :
    scale (scale x y z*x) y (scale x y z*z) * scale x y z = 1 := by
  have ht : scale x y z ≠ 0 := div_ne_zero h e
  have hs : scale x y z * (z^2-x^2) = 1+y^2 := div_mul_cancel₀ _ e
  generalize scale x y z = t at *
  unfold scale
  rw [show (t*z)^2 - (t*x)^2 = t^2 * (z^2-x^2) by ring, ← hs]
  field_simp

theorem level (x y z : F) :
    (1+x^2+y^2-z^2)^2 = 4*x^2*y^2 + num x y z - 4*z^2 := by
  unfold num
  ring

variable [CharZero F]

def K (D : F → F → F → A) (y a b : F) : A := D ((b-a)/2) y ((a+b)/2)

def Reciprocal (D : F → F → F → A) : Prop :=
  ∀ y a b, y ≠ 0 → a ≠ 0 → b ≠ 0 →
    K D y a b + K D y ((1+y^2)/a) ((1+y^2)/b) = K D y a 0 - K D y b 0

theorem rescale (D : F → F → F → A) (odd : ∀ a b c, D (-a) b c = -D a b c)
    (diag : ∀ a b, D a b a = 0) (inv : Reciprocal D)
    (x y z : F) (h : y ≠ 0) (u : z-x ≠ 0) (v : z+x ≠ 0) :
    D x y z = D (scale x y z*x) y (scale x y z*z) := by
  have a : ((1+y^2)/(z+x) - (1+y^2)/(z-x))/2 = -(scale x y z*x) := by
    unfold scale
    rw [show z^2-x^2 = (z-x)*(z+x) by ring]
    field_simp
    ring
  have b : ((1+y^2)/(z-x) + (1+y^2)/(z+x))/2 = scale x y z*z := by
    unfold scale
    rw [show z^2-x^2 = (z-x)*(z+x) by ring]
    field_simp
    ring
  have del := inv y (z-x) (z+x) h u v
  have zz (w : F) : K D y w 0 = 0 := by
    rw [K, zero_sub, add_zero, neg_div, odd, diag, neg_zero]
  rw [zz, zz, K, K, a, b, odd,
      show (z+x-(z-x))/2 = x by ring, show (z-x+(z+x))/2 = z by ring,
      sub_zero, ← sub_eq_add_neg, sub_eq_zero] at del
  exact del

end BeilinsonSoule.Trapezoid
