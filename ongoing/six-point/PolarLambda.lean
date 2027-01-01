import PolarRootLaw

/-!
The functional equation needs the Leibniz rule only on pairs of exterior
powers. This is the input needed for induction on the homological degree.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


open Polynomial

variable {V : Type} [AddCommGroup V] [Module ℚ V] (E : Fun n →ₗ[ℚ] V) {w : ℕ}

def ExteriorRule (E : Fun n →ₗ[ℚ] V) :=
  ∀ i j, E (PolyRep.coeff n i * PolyRep.coeff n j) =
    (PolyRep.coeff n i 1) • E (PolyRep.coeff n j) +
    (PolyRep.coeff n j 1) • E (PolyRep.coeff n i)

theorem lambda_one_side (a : ℚ) (y : Fun n)
    (h : ∀ i, E (PolyRep.coeff n i * y) =
      (PolyRep.coeff n i 1) • E y + (y 1) • E (PolyRep.coeff n i)) :
    E (PolyRep.value n a * y) =
      (PolyRep.value n a 1) • E y + (y 1) • E (PolyRep.value n a) := by
  simp only [value_sum,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,h,
    Finset.sum_apply,Pi.smul_apply,Finset.sum_smul,Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_add,smul_assoc,smul_comm (y 1)]

theorem lambda_both (h : ExteriorRule E) (a b : ℚ) :
    E (PolyRep.value n a * PolyRep.value n b) =
      ((1+a)^n) • E (PolyRep.value n b) + ((1+b)^n) • E (PolyRep.value n a) := by
  rw [← value_at_one,← value_at_one n b]
  refine lambda_one_side E a _ (fun i => ?_)
  rw [mul_comm,add_comm,lambda_one_side E b _ (fun j => h j i)]

theorem lambda_one (h : ExteriorRule E) : E 1 = 0 := by
  have he := h 0 0
  simpa [PolyRep.coeff_zero,eq_comm] using he

def evaluated (l : V →ₗ[ℚ] ℚ) : ℚ[X] :=
  ∑ i ∈ Finset.range (n+1), C (l (E (PolyRep.coeff n i))) * X ^ i

theorem evaluated_coeff (l : V →ₗ[ℚ] ℚ) (i : ℕ) :
    (evaluated E l).coeff i = l (E (PolyRep.coeff n i)) := by
  simp only [evaluated,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  · rw [coeff_high (by omega),map_zero,map_zero]

theorem evaluated_value (l : V →ₗ[ℚ] ℚ) (a : ℚ) :
    (evaluated E l).eval a = l (E (PolyRep.value n a)) := by
  simp only [evaluated,value_sum,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,
    map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem lambda_law (h : ExteriorRule E)
    (hp : ∀ i, E (sq n (PolyRep.coeff n i)) = (2:ℚ)^w • E (PolyRep.coeff n i))
    (l : V →ₗ[ℚ] ℚ) : RootLaw n w (evaluated E l) := by
  have he (a) : (2:ℚ)^w • E (PolyRep.value n a) = E (sq n (PolyRep.value n a)) := by
    simp only [value_sum,map_sum,map_smul,hp,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..
  refine ⟨?_,?_,?_⟩
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [evaluated_coeff,coeff_high hi,map_zero,map_zero]
  · rw [evaluated_coeff,PolyRep.coeff_zero,lambda_one E h,map_zero]
  refine Polynomial.funext fun a => ?_
  simp only [eval_sub,eval_add,eval_mul,eval_comp,eval_neg,eval_pow,eval_one,eval_X,
    eval_C,evaluated_value]
  have hh := congrArg l (he (-(a^2)))
  rw [sq_value,lambda_both E h] at hh
  simpa only [map_add,map_smul,smul_eq_mul,sub_eq_add_neg] using hh

theorem lambda_kill (h : ExteriorRule E)
    (hp : ∀ i, E (sq n (PolyRep.coeff n i)) = (2:ℚ)^w • E (PolyRep.coeff n i))
    (hn : n < w) (i : ℕ) : E (PolyRep.coeff n i) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro l
  rw [← evaluated_coeff,root_zero hn (lambda_law E h hp l),Polynomial.coeff_zero]

#print axioms lambda_one_side
#print axioms lambda_both
#print axioms lambda_one
#print axioms evaluated_coeff
#print axioms evaluated_value
#print axioms lambda_law
#print axioms lambda_kill

end WeightProof.Polar
