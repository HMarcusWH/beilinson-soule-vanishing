import Mathlib.Algebra.Group.ForwardDiff
import NewtonDegree

/-!
The derivative of the interpolation polynomial at zero projects to primitives.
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

def diffCoeff (d j : ℕ) : ℚ := (-1:ℚ)^(d-j) * d.choose j

def slope (d j : ℕ) : ℚ := -(diffCoeff d j) / ((-1:ℚ)^d * j)

theorem finite_sum (hi : i < d) :
    ∑ j ∈ Finset.range (d+1), diffCoeff d j * (j:ℚ)^i = 0 := by
  have he := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℚ) hi) 0
  rw [fwdDiff_iter_eq_sum_shift] at he
  simpa only [zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,nsmul_eq_mul,mul_one,zero_add,Pi.zero_apply,diffCoeff] using he

theorem slope_power (hi : 0 < i) (hin : i ≤ d) :
    (∑ j ∈ Finset.range d, slope d (j+1) * ((j+1:ℕ):ℚ)^i) = if i=1 then 1 else 0 := by
  cases i with
  | zero => omega
  | succ i =>
    have he := finite_sum (d := d) (i := i) (by omega)
    rw [Finset.sum_range_succ'] at he
    have hh := eq_neg_of_add_eq_zero_left he
    have ha (j : ℕ) : slope d (j+1) * ((j+1:ℕ):ℚ)^(i+1) =
        -(1 / ((-1:ℚ)^d)) * (diffCoeff d (j+1) * ((j+1:ℕ):ℚ)^i) := by
      have hn : ((j+1:ℕ):ℚ) ≠ 0 := by positivity
      rw [slope,pow_succ]
      field_simp
    simp_rw [ha]
    rw [← Finset.mul_sum,hh]
    cases i with
    | zero => simp [diffCoeff]
    | succ i => simp

def slopeMap (F : Type) [Field F] (d : ℕ) : Space F d →ₗ[ℚ] Space F d :=
  ∑ j ∈ Finset.range d, slope d (j+1) • amplify F d (j+1)

theorem slope_eq (hd : 0 < d) (x : Space F d) : slopeMap F d x = first F d x := by
  suffices hh : degrees F d ≤ LinearMap.ker (slopeMap F d - first F d) from
    sub_eq_zero.mp (hh (all_degrees F hd x))
  refine Submodule.span_le.mpr ?_
  rintro y ⟨i,hi,hin,h⟩
  change slopeMap F d y - first F d y = 0
  rw [slopeMap,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,h.2,smul_smul]
  rw [← Finset.sum_smul,slope_power hi hin,first]
  split
  next he =>
    subst i
    rw [one_smul,isolate_fixed h.1,sub_self]
  next he =>
    rw [zero_smul,isolate_kill h.1 hi hin (Ne.symm he),sub_self]

#print axioms finite_sum
#print axioms slope_power
#print axioms slope_eq

end WeightProof.Newton
