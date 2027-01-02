import SlotPair

/-!
A swap on a finite summand intertwines two placements. It fixes a disjoint third summand.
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


def Holds (e x : R) : Prop := e*x = x ∧ x*e = x

def Separate (e : R) (a b : Slot R) : Prop :=
  e*(a.p*b.i)*e = 0 ∧ e*(b.p*a.i)*e = 0

theorem separate_of_apart {a b : Slot R} (e : R) (h : Apart a b) : Separate e a b := by
  simp [Separate,h.1,h.2]

def flipOn (e : R) (a b : Slot R) := 1 + (b.i-a.i)*e*(a.p-b.p)

variable {e : R} {a b : Slot R}

theorem flip_i (he : e*e=e) (h : Separate e a b) : flipOn e a b * (a.i*e) = b.i*e := by
  have hh : e*((a.p-b.p)*a.i)*e = e := by
    rw [sub_mul,a.ret,mul_sub,mul_one,sub_mul,he,h.2,sub_zero]
  unfold flipOn
  rw [add_mul,one_mul,mul_assoc,← mul_assoc (a.p-b.p),mul_assoc,← mul_assoc e,hh]
  noncomm_ring

theorem flip_p (he : e*e=e) (h : Separate e a b) : e*b.p * flipOn e a b = e*a.p := by
  have hh : e*(b.p*(b.i-a.i))*e = e := by
    rw [mul_sub,b.ret,mul_sub,mul_one,sub_mul,he,h.2,sub_zero]
  unfold flipOn
  rw [mul_add,mul_one,← mul_assoc,← mul_assoc,mul_assoc e,hh]
  noncomm_ring

theorem flip_self (he : e*e=e) (h : Separate e a b) : flipOn e a b * flipOn e a b = 1 := by
  have h' : Separate e b a := ⟨h.2,h.1⟩
  have hs : flipOn e b a = flipOn e a b := by unfold flipOn; noncomm_ring
  have hi := flip_i he h'
  rw [hs] at hi
  have hh : flipOn e a b * ((b.i-a.i)*e) = -((b.i-a.i)*e) := by
    rw [sub_mul,mul_sub,hi,flip_i he h]
    abel
  calc
    _ = flipOn e a b + flipOn e a b * ((b.i-a.i)*e) * (a.p-b.p) := by
      conv => lhs; rhs; unfold flipOn
      rw [mul_add,mul_one,mul_assoc (flipOn e a b)]
    _ = _ := by rw [hh,neg_mul]; exact add_neg_cancel_right _ _

def swap (he : e*e=e) (h : Separate e a b) : Rˣ :=
  ⟨flipOn e a b,flipOn e a b,flip_self he h,flip_self he h⟩

theorem swap_intertwines (he : e*e=e) (h : Separate e a b) {x : Rˣ} (hx : Holds e (x.val-1)) :
    swap he h * lift a x = lift b x * swap he h := by
  apply Units.ext
  change flipOn e a b * place a x.val = place b x.val * flipOn e a b
  have hh (u : Slot R) : u.i * (x.val-1) * u.p = u.i*e * (x.val-1) * (e*u.p) := by
    rw [mul_assoc u.i e,hx.1,mul_assoc u.i _ (e*u.p),← mul_assoc (x.val-1),hx.2,mul_assoc]
  unfold place
  rw [mul_add,mul_one,add_mul,one_mul,hh a,hh b,← mul_assoc (flipOn e a b),← mul_assoc (flipOn e a b),
    flip_i he h,mul_assoc (b.i*e*(x.val-1)),flip_p he h]

theorem swap_fixes (he : e*e=e) (h : Separate e a b) {c : Slot R}
    (hu : Apart a c) (hv : Apart b c) (x : Rˣ) :
    swap he h * lift c x = lift c x * swap he h := by
  apply Units.ext
  change flipOn e a b * place c x.val = place c x.val * flipOn e a b
  have hi : flipOn e a b * c.i = c.i := by
    rw [flipOn,add_mul,one_mul,mul_assoc,sub_mul a.p b.p,hu.1,hv.1,sub_self,mul_zero,add_zero]
  have hp : c.p * flipOn e a b = c.p := by
    rw [flipOn,mul_add,mul_one,← mul_assoc,← mul_assoc,mul_sub c.p b.i,hv.2,hu.2,
      sub_self,zero_mul,zero_mul,add_zero]
  unfold place
  rw [mul_add,mul_one,add_mul,one_mul,← mul_assoc,← mul_assoc,hi,
    mul_assoc (c.i*(x.val-1)),hp]

#print axioms separate_of_apart
#print axioms flip_i
#print axioms flip_p
#print axioms flip_self
#print axioms swap_intertwines
#print axioms swap_fixes

end WeightProof.Socket
