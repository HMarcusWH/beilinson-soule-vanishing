import PoleFraction

/-!
Symbols compose. Two representatives of a symbol differ by a finite-rank map.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open Polynomial

variable {k l : Kt F} {f g : Oper F}

theorem rep_neg (h : Rep k f) : Rep (-k) (-f) := by
  obtain ⟨a,b,hb,ha,hf⟩ := h
  refine ⟨-a,b,hb,by rw [map_neg,neg_mul,ha],?_⟩
  rw [map_neg,← zero_sub f,mul_sub,mul_zero,zero_sub,neg_sub_neg,← neg_sub]
  exact tiny_neg hf

theorem rep_add (h : Rep k f) (i : Rep l g) : Rep (k+l) (f+g) := by
  obtain ⟨a,b,hb,ha,hf⟩ := h
  obtain ⟨c,d,hd,hc,hg⟩ := i
  refine ⟨d*a+b*c,b*d,mul_ne_zero hb hd,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ha,hc]
    ring
  · have hh := tiny_add (mul_tiny (left F d) hf) (mul_tiny (left F b) hg)
    rw [map_mul,mul_add,map_add,map_mul,map_mul,add_sub_add_comm,
        ← map_mul,mul_comm b d,map_mul]
    rw [mul_sub,mul_sub,← mul_assoc,← mul_assoc (left F b) (left F d)] at hh
    rw [← map_mul (left F) b d,mul_comm b d,map_mul] at hh
    exact hh

theorem rep_mul (h : Rep k f) (i : Rep l g) : Rep (k*l) (f*g) := by
  obtain ⟨a,b,hb,ha,hf⟩ := h
  obtain ⟨c,d,hd,hc,hg⟩ := i
  refine ⟨a*c,d*b,mul_ne_zero hd hb,?_,?_⟩
  · rw [map_mul,map_mul,ha,hc]
    ring
  · have hh := tiny_add (mul_tiny (left F d) (tiny_mul hf g)) (mul_tiny (left F a) hg)
    rw [sub_mul,mul_sub,mul_sub,← mul_assoc (left F d) (left F a),
        ← map_mul (left F) d a,mul_comm d a,map_mul,mul_assoc (left F a) (left F d),
        sub_add_sub_cancel] at hh
    rw [map_mul,map_mul,mul_assoc (left F d),← mul_assoc (left F b)]
    exact hh

theorem rep_sub (h : Rep k f) (i : Rep l g) : Rep (k-l) (f-g) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact rep_add h (rep_neg i)

theorem rep_tiny (h : Rep 0 f) : Tiny f := by
  obtain ⟨a,b,hb,ha,hf⟩ := h
  rw [zero_mul,← map_zero (j F)] at ha
  rw [jin ha,map_zero,sub_zero] at hf
  exact tiny_cancel hb hf

theorem rep_diff (h : Rep k f) (i : Rep k g) : Tiny (f-g) := by
  have hh := rep_sub h i
  rw [sub_self] at hh
  exact rep_tiny hh

theorem rep_sum {ι : Type} (s : Finset ι) {x : ι → Kt F} {y : ι → Oper F}
    (h : ∀ i ∈ s, Rep (x i) (y i)) :
    Rep (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact rep_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact rep_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

#print axioms rep_neg
#print axioms rep_add
#print axioms rep_mul
#print axioms rep_sub
#print axioms rep_tiny
#print axioms rep_diff
#print axioms rep_sum

end WeightProof.Pole
