import NewtonPad
import FrameEndpoint

/-!
Read the desired weight from only d exterior powers, even when the primitive input is in a much larger rank.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Newton

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}

open Polynomial

def readWeight (n m w : ℕ) : ℚ[X] →ₗ[ℚ] ℚ :=
  (lcoeff ℚ 1).comp ((isolate (squareMap n) w n).comp (unpad n (m-n)))

def factor (n m w i : ℕ) := readWeight n m w (X^i)

theorem sample_read (L : ℚ[X] →ₗ[ℚ] ℚ) (P : ℚ[X]) (h : P.coeff 0 = 0) :
    L (sample n 1 P) =
      ∑ i ∈ Finset.range n, L (X^(i+1)) * P.coeff (i+1) := by
  change L (sampled n 1 P) = _
  rw [sampled,Finset.sum_range_succ',one_mul,h,zero_smul,add_zero,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,one_mul,smul_eq_mul,mul_comm]

theorem unpad_weight {x : Stage F d n} (u : n ≤ m) (w : ℕ) (l : K F d →ₗ[ℚ] ℚ) :
    (∑ i ∈ Finset.range n, factor n m w (i+1) *
      l (Stable.test (lambda m (i+1)) (pfwd d (SquareGL.pad F u) x))) =
      l (isolate (Integral.psi F d) w n (ι n x)) := by
  obtain ⟨E,hE⟩ := Modular.over_field x
  let H := E.comp (withdraw u)
  have he (i : ℕ) : (series H l).coeff i =
      l (Stable.test (lambda m i) (pfwd d (SquareGL.pad F u) x)) := by
    change (evaluated H l).coeff i = _
    unfold H
    rw [evaluated_coeff,LinearMap.comp_apply,withdraw_lambda,hE _,test_comp,gl_pad]
  have hz : (series H l).coeff 0 = 0 := by
    change (evaluated H l).coeff 0 = _
    have ht : withdraw u 1 = 1 := rfl
    unfold H
    rw [evaluated_coeff,PolyRep.coeff_zero,LinearMap.comp_apply,ht,
      lambda_one E (series_rule hE),map_zero]
  simp_rw [← he]
  unfold factor
  rw [← sample_read _ _ hz,readWeight,LinearMap.comp_apply,LinearMap.comp_apply]
  unfold H
  rw [series_extract]
  exact square_project hE w n l

theorem at_rank [Infinite F] (hd : 0 < d) (hm : d < m) (y : Stage F d m) :
    ∃ x : Stage F d d, pfwd d (SquareGL.pad F hm.le) x = y ∧ ι d x = ι m y := by
  obtain ⟨x,hx⟩ := Frame.primitive_surj hd le_rfl (ι m y)
  refine ⟨x,Frame.primitive_inj hd hm (prim_injective ?_),hx⟩
  rw [← hx,prim_apply,prim_apply,coe_pfwd,full_pad]

theorem prescribed [Infinite F] (hd : 0 < d) (hm : d < m) (y : Stage F d m) (w : ℕ) :
    (∑ i ∈ Finset.range d, factor d m w (i+1) • Stable.test (lambda m (i+1)) y) =
      isolate (Integral.psi F d) w d (ι m y) := by
  obtain ⟨x,hx,he⟩ := at_rank hd hm y
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro l
  rw [map_sub,map_sum,sub_eq_zero,← he,← hx]
  simp only [map_smul,smul_eq_mul]
  exact unpad_weight hm.le w l

#print axioms sample_read
#print axioms unpad_weight
#print axioms at_rank
#print axioms prescribed

end WeightProof.Newton
