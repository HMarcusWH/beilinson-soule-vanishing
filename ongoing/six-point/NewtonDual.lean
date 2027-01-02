import NewtonPolynomial
import PolarLambda

/-!
The polynomial matrix acts on the entire dual series by precomposing with the Adams operation.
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

variable {x : Stage F d n} {E : Fun n →ₗ[ℚ] K F d}

theorem series_rule (h : Linearizes x E) : ExteriorRule E := by
  intro i j
  rw [coeff_lambda,coeff_lambda,char_one,char_one,h.leib]

theorem series_psi (h : Linearizes x E) (a : ℚ) :
    E (sq n (PolyRep.value n a)) = Integral.psi F d (E (PolyRep.value n a)) := by
  simp only [value_sum,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_lambda,h (lambda n i),Stable.test,LinearMap.comp_apply,Integral.psi_ι,h.adams]

def dualMap (T : K F d →ₗ[ℚ] K F d) :
    (K F d →ₗ[ℚ] ℚ) →ₗ[ℚ] (K F d →ₗ[ℚ] ℚ) where
  toFun l := l.comp T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def series (E : Fun n →ₗ[ℚ] K F d) : (K F d →ₗ[ℚ] ℚ) →ₗ[ℚ] ℚ[X] where
  toFun := evaluated E
  map_add' l f := by
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_add,evaluated_coeff,evaluated_coeff,evaluated_coeff,
      LinearMap.add_apply]
  map_smul' c l := by
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_smul,evaluated_coeff,evaluated_coeff,
      LinearMap.smul_apply,RingHom.id_apply]

theorem series_degree (E : Fun n →ₗ[ℚ] K F d) (l : K F d →ₗ[ℚ] ℚ) :
    (series E l).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    change (evaluated E l).coeff i = _
    rw [evaluated_coeff,coeff_high hi,map_zero,map_zero]

theorem series_square (h : Linearizes x E) (l : K F d →ₗ[ℚ] ℚ) :
    squareMap n (series E l) = series E (dualMap (Integral.psi F d) l) := by
  refine squareMap_eq (series_degree ..) (Polynomial.funext fun a => ?_)
  change eval a ((evaluated E (l.comp (Integral.psi F d))).comp (-(X^2))) =
    eval a ((1+X)^n * (evaluated E l).comp (-X) + (1-X)^n * evaluated E l)
  simp only [eval_add,eval_mul,eval_comp,eval_neg,eval_pow,eval_one,eval_X,
    evaluated_value,LinearMap.comp_apply,← series_psi h,sq_value,lambda_both E (series_rule h),
    map_add,map_smul,smul_eq_mul,sub_eq_add_neg]

theorem dual_isolate (T : K F d →ₗ[ℚ] K F d) (w r : ℕ) (l : K F d →ₗ[ℚ] ℚ) (a : K F d) :
    (isolate (dualMap T) w r l) a = l (isolate T w r a) := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    rw [isolate,isolate]
    split
    · exact ih _
    simp only [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.id_apply,map_smul,map_sub]
    change _ • (isolate (dualMap T) w r l (T a) - _ • isolate (dualMap T) w r l a) = _
    rw [ih,ih,isolate_map T (fun _ => rfl)]

theorem square_project (h : Linearizes x E) (w r : ℕ) (l : K F d →ₗ[ℚ] ℚ) :
    (isolate (squareMap n) w r (series E l)).coeff 1 =
      l (isolate (Integral.psi F d) w r (ι n x)) := by
  rw [isolate_map (series E) (series_square h)]
  change (evaluated E _).coeff 1 = _
  rw [evaluated_coeff,PolyRep.coeff_one,h _,test_std,dual_isolate]

#print axioms series_rule
#print axioms series_psi
#print axioms series_degree
#print axioms series_square
#print axioms dual_isolate
#print axioms square_project

end WeightProof.Newton
