import NewtonInput
import Mathlib.Algebra.Polynomial.Expand

/-!
Finite coefficient extraction for the square operation.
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

def sampled (d k : ℕ) (P : ℚ[X]) : ℚ[X] :=
  ∑ i ∈ Finset.range (d+1), (P.coeff (k*i)) • (X:ℚ[X])^i

theorem sampled_low (P : ℚ[X]) (k : ℕ) (hi : i ≤ d) :
    (sampled d k P).coeff i = P.coeff (k*i) := by
  simp only [sampled,finsetSum_coeff,coeff_smul,coeff_X_pow,smul_eq_mul,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_range,ite_eq_left_iff]
  simp [hi]

theorem sampled_high (P : ℚ[X]) (k : ℕ) (hi : d < i) :
    (sampled d k P).coeff i = 0 := by
  simp only [sampled,finsetSum_coeff,coeff_smul,coeff_X_pow,smul_eq_mul,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_range]
  rw [ite_eq_right (by omega)]

def sample (d k : ℕ) : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun := sampled d k
  map_add' P Q := by simp only [sampled,coeff_add,add_smul,Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [sampled,coeff_smul,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem sample_eq {P : ℚ[X]} (hp : P.natDegree ≤ d) :
    sample d 1 P = P := by
  apply Polynomial.ext
  intro i
  change (sampled d 1 P).coeff i = _
  rcases le_or_gt i d with hi|hi
  · rw [sampled_low _ _ hi,one_mul]
  rw [sampled_high _ _ hi,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)]

theorem even_part {P : ℚ[X]} (hp : P.natDegree ≤ d) :
    sample d 2 (P.comp (X^2)) = P := by
  apply Polynomial.ext
  intro i
  change (sampled d 2 _).coeff i = _
  rcases le_or_gt i d with hi|hi
  · rw [sampled_low _ _ hi,← expand_eq_comp_X_pow,coeff_expand_mul' (by decide : 0 < 2)]
  rw [sampled_high _ _ hi,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)]

def turn : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun P := P.comp (-X)
  map_add' _ _ := add_comp ..
  map_smul' _ _ := smul_comp ..

def kernelSum (d : ℕ) : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun P := (1+X)^d * P.comp (-X) + (1-X)^d * P
  map_add' P Q := by rw [add_comp,mul_add,mul_add];abel
  map_smul' c P := by
    rw [smul_comp,RingHom.id_apply,mul_smul_comm,mul_smul_comm,smul_add]

def squareMap (d : ℕ) : ℚ[X] →ₗ[ℚ] ℚ[X] :=
  turn.comp ((sample d 2).comp (kernelSum d))

theorem squareMap_eq {P Q : ℚ[X]} (hq : Q.natDegree ≤ d)
    (he : Q.comp (-(X^2)) = (1+X)^d * P.comp (-X) + (1-X)^d * P) :
    squareMap d P = Q := by
  have ht : (Q.comp (-X)).natDegree ≤ d :=
    (natDegree_comp_le ..).trans (by simpa using hq)
  have he' : kernelSum d P = (Q.comp (-X)).comp (X^2) := by
    rw [comp_assoc,neg_comp,X_comp,he]
    rfl
  rw [squareMap,LinearMap.comp_apply,LinearMap.comp_apply,he',even_part ht]
  exact comp_neg_X_comp_neg_X _

#print axioms sampled_low
#print axioms sampled_high
#print axioms sample_eq
#print axioms even_part
#print axioms squareMap_eq

end WeightProof.Newton
