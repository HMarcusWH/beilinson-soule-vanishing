module

public import Research.CubicPaths
public import Mathlib.Tactic.FieldSimp

/-! Products of units occurring after the two changes of common pole. -/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.PoleUnits

open BeilinsonSoule.FrameRoute BeilinsonSoule.OrderWitness BeilinsonSoule.CubicPaths

variable {k V : Type} [Field k] [AddCommGroup V]

def edge (a c b d : kˣ) : Q kˣ := (a,c,b⁻¹,d⁻¹)

def ab4Q (s t l z w : kˣ) := edge (t^4) (-(s*z*t)/w) (-(s*w*t)/l) (-t)
def ac4Q (s t l z w : kˣ) := edge (t^4) (-(s*z*t)/w) (z*l*t) (t^2)⁻¹
def bc4Q (s t l z w : kˣ) := edge (-(s*w*t)/l) (-t) (z*l*t) (t^2)⁻¹

def ab23Q (s t l _w : kˣ) := edge (-(t^5)/s^3) (s/t) (-s/(t*l)) (l/(s*t))
def ac23Q (s t _l w : kˣ) := edge (-(t^5)/s^3) (s/t) (w/(s*t)) (-(s*t^5)/w)
def bc23Q (s t l w : kˣ) := edge (-s/(t*l)) (l/(s*t)) (w/(s*t)) (-(s*t^5)/w)

theorem vpow (v : Order k) (s : kˣ) (m : ℕ) : v.v (s^m) = m * v.v s := by
  induction m with
  | zero => simp [OrderWitness.one]
  | succ m ih => rw [pow_succ,v.mul,ih]; push_cast; ring

theorem vdiv (v : Order k) (x y : kˣ) : v.v (x/y) = v.v x - v.v y := by
  rw [div_eq_mul_inv,v.mul,OrderWitness.inv,sub_eq_add_neg]

theorem ab4_product (s t l z w : kˣ) :
    mon (-1,0,0,-4) (ab4Q s t l z w) = 1 := by
  apply Units.ext
  norm_num [mon,ab4Q,edge]
  field_simp

theorem ab4_cost (v : Order k) (s t l z w : kˣ)
    (hs : v.v s = 1)
    (ht : v.v t = -2)
    (hl : v.v l = 0)
    (hz : v.v z = -5)
    (hw : v.v w = -5) :
    cost v (ab4Q s t l z w) = (-8,-1,6,2) := by
  norm_num [cost,ab4Q,edge,vdiv,vpow,v.mul,OrderWitness.inv,OrderWitness.neg,hs,ht,hl,hz,hw]

theorem ac4_product (s t l z w : kˣ) :
    mon (-1,0,0,2) (ac4Q s t l z w) = 1 := by
  apply Units.ext
  norm_num [mon,ac4Q,edge]
  field_simp

theorem ac4_cost (v : Order k) (s t l z w : kˣ)
    (hs : v.v s = 1)
    (ht : v.v t = 1)
    (hl : v.v l = 0)
    (hz : v.v z = 1)
    (hw : v.v w = 0) :
    cost v (ac4Q s t l z w) = (4,3,-2,2) := by
  norm_num [cost,ac4Q,edge,vdiv,vpow,v.mul,OrderWitness.inv,OrderWitness.neg,hs,ht,hl,hz,hw]

theorem bc4_product (s t l z w : kˣ) :
    mon (0,2,0,-1) (bc4Q s t l z w) = 1 := by
  apply Units.ext
  norm_num [mon,bc4Q,edge]


theorem bc4_cost (v : Order k) (s t l z w : kˣ)
    (hs : v.v s = -1)
    (ht : v.v t = -1)
    (hl : v.v l = -1)
    (hz : v.v z = -4)
    (hw : v.v w = -4) :
    cost v (bc4Q s t l z w) = (-5,-1,6,-2) := by
  norm_num [cost,bc4Q,edge,vdiv,vpow,v.mul,OrderWitness.inv,OrderWitness.neg,hs,ht,hl,hz,hw]

theorem ab23_product (s t l w : kˣ) :
    mon (-1,-3,1,1) (ab23Q s t l w) = 1 := by
  apply Units.ext
  norm_num [mon,ab23Q,edge]
  field_simp

theorem ab23_cost (v : Order k) (s t l w : kˣ)
    (hs : v.v s = -1)
    (ht : v.v t = 1)
    (hl : v.v l = -2)
    (_hw : v.v w = -2) :
    cost v (ab23Q s t l w) = (8,-2,0,2) := by
  norm_num [cost,ab23Q,edge,vdiv,vpow,v.mul,OrderWitness.inv,OrderWitness.neg,hs,ht,hl ]

theorem ac23_product (s t l w : kˣ) :
    mon (-2,-6,-1,-1) (ac23Q s t l w) = -1 := by
  apply Units.ext
  norm_num [mon,ac23Q,edge]
  field_simp

theorem ac23_cost (v : Order k) (s t l w : kˣ)
    (hs : v.v s = 1)
    (ht : v.v t = 2)
    (_hl : v.v l = 0)
    (hw : v.v w = 2) :
    cost v (ac23Q s t l w) = (7,-1,1,-9) := by
  norm_num [cost,ac23Q,edge,vdiv,vpow,v.mul,OrderWitness.inv,OrderWitness.neg,hs,ht,hw]

theorem bc23_product (s t l w : kˣ) :
    mon (2,2,-1,-1) (bc23Q s t l w) = -1 := by
  apply Units.ext
  norm_num [mon,bc23Q,edge]
  field_simp

theorem bc23_cost (v : Order k) (s t l w : kˣ)
    (hs : v.v s = -2)
    (ht : v.v t = -1)
    (hl : v.v l = -4)
    (hw : v.v w = -6) :
    cost v (bc23Q s t l w) = (3,-1,3,1) := by
  norm_num [cost,bc23Q,edge,vdiv,vpow,v.mul,OrderWitness.inv,OrderWitness.neg,hs,ht,hl,hw]

end BeilinsonSoule.PoleUnits
