import IncidenceLayer

/-!
The derivative at the first level controls each successive layer. This statement works for arbitrary generators of the ideal.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.AbelianGrowth WeightProof.PatternTransfer
open Filter SixPoint.Elimination
open scoped Classical

open Matrix MvPolynomial

namespace WeightProof.Incidence

variable {S : Type} [CommRing S] {I : Ideal S} {k d m n : ℕ}
variable {ι κ μ : Type} {x a h : ι → S}


variable [Fintype ι]

def slope (a h : ι → S) (p : MvPolynomial ι S) : S :=
  ∑ j, eval a (pderiv j p) * h j

theorem slope_mul (p : MvPolynomial ι S) (i : ι) :
    slope a h (p * X i) = slope a h p * a i + eval a p * h i := by
  unfold slope
  simp only [pderiv_mul,map_add,map_mul,eval_X,add_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [pderiv_X_of_ne (Ne.symm hj)]
      simp
    · simp

omit [Fintype ι] in
theorem near {v : ι → S} (hv : Deep (I^k) v) (hk : k ≠ 0) : Deep I v :=
  fun i => Ideal.pow_le_self hk (hv i)

theorem taylor (p : MvPolynomial ι S) (hk : k ≠ 0) (hx : Deep I (x-a))
    (hh : Deep (I^k) h) :
    eval (x+h) p - eval x p - slope a h p ∈ I^(k+1) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [slope]
  | add p q hp hq =>
    have he : slope a h (p+q) = slope a h p + slope a h q := by
      simp only [slope,map_add,add_mul,Finset.sum_add_distrib]
    rw [map_add,map_add,he,add_sub_add_comm,add_sub_add_comm]
    exact (I^(k+1)).add_mem hp hq
  | mul_X p i hp =>
    have hs : slope a h p ∈ I^k :=
      (I^k).sum_mem fun j _ => (I^k).mul_mem_left _ (hh j)
    have hxa : Deep I (x+h-a) := by
      rw [add_sub_right_comm]
      exact deep_add hx (near hh hk)
    have hb : (x i - a i) * slope a h p ∈ I^(k+1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul (hx i) hs
    have hc : (eval (x+h) p - eval a p) * h i ∈ I^(k+1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul (congruence p hxa) (hh i)
    rw [map_mul,map_mul,eval_X,eval_X,Pi.add_apply,slope_mul]
    have hd := (I^(k+1)).mul_mem_right (x i) hp
    convert (I^(k+1)).add_mem ((I^(k+1)).add_mem hd hb) hc using 1
    ring

#print axioms slope_mul
#print axioms near
#print axioms taylor

end WeightProof.Incidence
