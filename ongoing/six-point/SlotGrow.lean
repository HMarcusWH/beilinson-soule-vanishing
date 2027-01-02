import SlotCut

/-!
Enlarging a local identity on the left and on the right in a regular ring.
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


structure Local (C : R → Prop) : Prop where
  zero : C 0
  add : ∀ {x y}, C x → C y → C (x+y)
  sub : ∀ {x y}, C x → C y → C (x-y)
  mul : ∀ {x y}, C x → C y → C (x*y)
  inv : ∀ x, C x → ∃ y, C y ∧ x*y*x=x

variable {C : R → Prop}

theorem extend_left (h : Local C) {e x : R} (he : e*e=e) (ce : C e) (cx : C x) :
    ∃ p, C p ∧ p*p=p ∧ Holds p e ∧ p*x=x := by
  let r := x-e*x
  have cr : C r := h.sub cx (h.mul ce cx)
  obtain ⟨y,cy,hy⟩ := h.inv r cr
  let w := r*y - r*y*e
  have er : e*r=0 := by rw [show r=x-e*x from rfl,mul_sub,← mul_assoc,he,sub_self]
  have we : w*e=0 := by rw [show w=r*y-r*y*e from rfl,sub_mul,mul_assoc (r*y),he,sub_self]
  have ew : e*w=0 := by
    unfold w
    rw [mul_sub,← mul_assoc,er,zero_mul,← mul_assoc,← mul_assoc,er,zero_mul,zero_mul,sub_self]
  have wr : w*r=r := by
    unfold w
    rw [sub_mul,hy,mul_assoc _ e,er,mul_zero,sub_zero]
  have ww : w*w=w := by
    change w * (r*y-r*y*e) = _
    rw [mul_sub,← mul_assoc,wr,← mul_assoc,← mul_assoc,wr]
  have wx : w*x=r := by
    change w*(x-e*x)=_ at wr
    rwa [mul_sub,← mul_assoc,we,zero_mul,sub_zero] at wr
  refine ⟨e+w,h.add ce (h.sub (h.mul cr cy) (h.mul (h.mul cr cy) ce)),?_,?_,?_⟩
  · rw [add_mul,mul_add,mul_add,he,we,ew,ww,add_zero,zero_add]
  · constructor <;> simp only [add_mul,mul_add,he,we,ew,add_zero]
  · rw [add_mul,wx,show r=x-e*x from rfl,add_sub_cancel]

theorem extend_right (h : Local C) {e x : R} (he : e*e=e) (ce : C e) (cx : C x) :
    ∃ p, C p ∧ p*p=p ∧ Holds p e ∧ x*p=x := by
  let r := x-x*e
  have cr : C r := h.sub cx (h.mul cx ce)
  obtain ⟨y,cy,hy⟩ := h.inv r cr
  let w := y*r - e*(y*r)
  have re : r*e=0 := by rw [show r=x-x*e from rfl,sub_mul,mul_assoc,he,sub_self]
  have ew : e*w=0 := by
    unfold w
    rw [mul_sub,← mul_assoc e e,he,sub_self]
  have we : w*e=0 := by
    unfold w
    rw [sub_mul,mul_assoc,re,mul_zero,mul_assoc,mul_assoc,re,mul_zero,mul_zero,sub_self]
  have rw' : r*w=r := by
    unfold w
    rw [mul_sub,← mul_assoc,hy,← mul_assoc,re,zero_mul,sub_zero]
  have ww : w*w=w := by
    change (y*r-e*(y*r))*w=_
    rw [sub_mul,mul_assoc,rw',mul_assoc,mul_assoc,rw']
  have xw : x*w=r := by
    change (x-x*e)*w=_ at rw'
    rwa [sub_mul,mul_assoc,ew,mul_zero,sub_zero] at rw'
  refine ⟨e+w,h.add ce (h.sub (h.mul cy cr) (h.mul ce (h.mul cy cr))),?_,?_,?_⟩
  · rw [add_mul,mul_add,mul_add,he,we,ew,ww,add_zero,zero_add]
  · constructor <;> simp only [add_mul,mul_add,he,we,ew,add_zero]
  · rw [mul_add,xw,show r=x-x*e from rfl,add_sub_cancel]

theorem meet_all (h : Local C) (S : Finset R) (hc : ∀ x ∈ S, C x) :
    ∃ e, C e ∧ e*e=e ∧ ∀ x ∈ S, Holds e x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,h.zero,zero_mul _,by simp⟩
  | @insert x S hx ih =>
    have cx := hc x (Finset.mem_insert_self _ _)
    obtain ⟨e,ce,he,hs⟩ := ih (fun y hy => hc y (Finset.mem_insert_of_mem hy))
    obtain ⟨p,cp,hp,pe,px⟩ := extend_left h he ce cx
    obtain ⟨q,cq,hq,qp,xq⟩ := extend_right h hp cp cx
    refine ⟨q,cq,hq,fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨by rw [← px,← mul_assoc,qp.1],xq⟩
    · exact holds_trans qp (holds_trans pe (hs y hy))

#print axioms extend_left
#print axioms extend_right
#print axioms meet_all

end WeightProof.Socket
