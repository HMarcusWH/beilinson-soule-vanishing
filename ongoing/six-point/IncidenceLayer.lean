import JetTest
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
Entrywise first-order estimates for a polynomial system above a fixed residual point.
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


/-- All entries are in the given ideal. -/
def Deep (I : Ideal S) (x : ι → S) := ∀ i, x i ∈ I

theorem deep_add {u v : ι → S} (hu : Deep I u) (hv : Deep I v) :
    Deep I (u+v) := fun i => I.add_mem (hu i) (hv i)

theorem deep_sub {u v : ι → S} (hu : Deep I u) (hv : Deep I v) :
    Deep I (u-v) := fun i => I.sub_mem (hu i) (hv i)

theorem deep_apply [Fintype ι] (A : Matrix κ ι S) (hh : Deep I h) :
    Deep I (A *ᵥ h) := by
  intro i
  exact I.sum_mem fun j _ => I.mul_mem_left (A i j) (hh j)

theorem layer_apply [Fintype ι] {A : Matrix κ ι S} (hA : ∀ i, Deep I (A i))
    (hh : Deep (I^k) h) : Deep (I^(k+1)) (A *ᵥ h) := by
  rw [pow_succ']
  intro i
  exact (I * I^k).sum_mem fun j _ => Ideal.mul_mem_mul (hA i j) (hh j)

theorem congruence (p : MvPolynomial ι S) (hx : Deep I (x-a)) :
    eval x p - eval a p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,eval_X,eval_X]
    have hi : x i - a i ∈ I := hx i
    have e := I.add_mem (I.mul_mem_right (x i) hp) (I.mul_mem_left (eval a p) hi)
    convert e using 1
    ring

#print axioms deep_add
#print axioms deep_sub
#print axioms deep_apply
#print axioms layer_apply
#print axioms congruence

end WeightProof.Incidence
