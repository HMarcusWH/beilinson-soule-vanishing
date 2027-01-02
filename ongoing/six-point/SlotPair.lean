import PassBand
import Mathlib.Tactic.NoncommRing

/-!
Placement of a unit on a split summand. Orthogonal placements commute.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Socket

variable {R : Type} [Ring R]


structure Slot (R : Type) [Ring R] where
  i : R
  p : R
  ret : p*i = 1

def same (R : Type) [Ring R] : Slot R := ⟨1,1,one_mul _⟩

def times (a b : Slot R) : Slot R where
  i := a.i*b.i
  p := b.p*a.p
  ret := by rw [mul_assoc, ← mul_assoc a.p, a.ret, one_mul, b.ret]

def Apart (a b : Slot R) : Prop := a.p * b.i = 0 ∧ b.p * a.i = 0

def place (a : Slot R) (x : R) : R := 1 + a.i*(x-1)*a.p

theorem place_one (a : Slot R) : place a 1 = 1 := by simp [place]

theorem place_mul (a : Slot R) (x y : R) : place a (x*y) = place a x * place a y := by
  unfold place
  have he : a.i*(x-1)*a.p * (a.i*(y-1)*a.p) = a.i*(x-1)*(y-1)*a.p := by
    rw [mul_assoc,← mul_assoc a.p,← mul_assoc a.p,a.ret,one_mul]
    simp only [mul_assoc]
  rw [add_mul,one_mul,mul_add,mul_one,he]
  noncomm_ring

def lift (a : Slot R) : Rˣ →* Rˣ where
  toFun x := ⟨place a x.val,place a x.inv,
    by rw [← place_mul,x.val_inv,place_one],by rw [← place_mul,x.inv_val,place_one]⟩
  map_one' := Units.ext (place_one _)
  map_mul' x y := Units.ext (place_mul a x.val y.val)

theorem lift_val (a : Slot R) (x : Rˣ) : (lift a x).val - 1 = a.i*(x.val-1)*a.p :=
  add_sub_cancel_left _ _

theorem lift_same (x : Rˣ) : lift (same R) x = x := by
  apply Units.ext
  change place (same R) x.val = x.val
  simp [place,same]

theorem lift_times (a b : Slot R) (x : Rˣ) : lift a (lift b x) = lift (times a b) x := by
  apply Units.ext
  suffices (lift a (lift b x)).val - 1 = (lift (times a b) x).val - 1 from sub_left_inj.mp this
  rw [lift_val,lift_val,lift_val]
  simp only [times,mul_assoc]

theorem lift_apart {a b : Slot R} (h : Apart a b) (x y : Rˣ) :
    lift a x * lift b y = lift b y * lift a x := by
  apply Units.ext
  change place a x.val * place b y.val = place b y.val * place a x.val
  have hz (u v : Slot R) (e : u.p*v.i = 0) (r s : R) :
      place u r * place v s = place u r + place v s - 1 := by
    have hh : u.i*(r-1)*u.p * (v.i*(s-1)*v.p) = 0 := by
      rw [mul_assoc,← mul_assoc u.p,← mul_assoc u.p,e,zero_mul,zero_mul,mul_zero]
    unfold place
    rw [add_mul,one_mul,mul_add,mul_one,hh]
    abel
  rw [hz _ _ h.1,hz _ _ h.2,add_comm]

#print axioms place_one
#print axioms place_mul
#print axioms lift_val
#print axioms lift_same
#print axioms lift_times
#print axioms lift_apart

end WeightProof.Socket
