import NewtonPolynomial

/-!
Undo multiplication by a unit series knowing only its first d coefficients.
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

def undo (d b : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (d+1), (1-(1+X)^b)^j

def unpad (d b : ℕ) : ℚ[X] →ₗ[ℚ] ℚ[X] :=
  (sample d 1).comp (LinearMap.mul ℚ _ (undo d b))

theorem sample_mul (d : ℕ) (Q P : ℚ[X]) :
    sample d 1 (Q * sample d 1 P) = sample d 1 (Q*P) := by
  apply Polynomial.ext
  intro i
  change (sampled d 1 _).coeff i = (sampled d 1 _).coeff i
  rcases le_or_gt i d with hi|hi
  · rw [sampled_low _ _ hi,sampled_low _ _ hi,one_mul,Polynomial.coeff_mul,
      Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab he => ?_
    have ha := Finset.mem_antidiagonal.mp he
    change _ * (sampled d 1 P).coeff ab.2 = _
    rw [sampled_low _ _ (by omega : ab.2 ≤ d),one_mul]
  rw [sampled_high _ _ hi,sampled_high _ _ hi]

theorem undo_spec (d b : ℕ) :
    ∃ Q : ℚ[X], undo d b * (1+X)^b = 1 - Q*X^(d+1) := by
  have ha : (X:ℚ[X]) ∣ 1-(1+X)^b := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    simp
  obtain ⟨R,hR⟩ := ha
  have hh := geom_sum_mul_neg (1-(1+X:ℚ[X])^b) (d+1)
  rw [sub_sub_cancel,hR,mul_pow,mul_comm (X^(d+1))] at hh
  exact ⟨R^(d+1),by rw [undo,hR];exact hh⟩

theorem unpad_spec {P : ℚ[X]} (hp : P.natDegree ≤ d) (b : ℕ) :
    unpad d b (sample d 1 ((1+X)^b * P)) = P := by
  change sample d 1 (undo d b * sample d 1 _) = P
  obtain ⟨Q,hQ⟩ := undo_spec d b
  rw [sample_mul,← mul_assoc,hQ,sub_mul,one_mul,mul_right_comm Q,map_sub,sample_eq hp]
  suffices hh : sample d 1 (Q*P*X^(d+1)) = 0 by rw [hh,sub_zero]
  apply Polynomial.ext
  intro i
  change (sampled d 1 _).coeff i = _
  rw [Polynomial.coeff_zero]
  rcases le_or_gt i d with hi|hi
  · rw [sampled_low _ _ hi,one_mul,coeff_mul_X_pow',ite_eq_right (by omega)]
  exact sampled_high _ _ hi

#print axioms sample_mul
#print axioms undo_spec
#print axioms unpad_spec

end WeightProof.Newton
