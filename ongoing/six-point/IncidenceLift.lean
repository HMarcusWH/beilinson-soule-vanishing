import IncidenceTaylor

/-!
A single linear splitting in the residue ring and polynomial syzygies lift the same equations through every power. No transition between unrelated solutions is assumed.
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


def values (p : κ → MvPolynomial ι S) (x : ι → S) : κ → S :=
  fun i => eval x (p i)

def linearization (p : κ → MvPolynomial ι S) (a : ι → S) : Matrix κ ι S :=
  Matrix.of fun i j => eval a (pderiv j (p i))

def rows (B : Matrix μ κ (MvPolynomial ι S)) (x : ι → S) : Matrix μ κ S :=
  B.map (eval x)

variable [Fintype κ] [Fintype μ] [Fintype ι]
variable {p : κ → MvPolynomial ι S} {B : Matrix μ κ (MvPolynomial ι S)}
    {U : Matrix ι κ S} {V : Matrix κ μ S}

omit [Fintype ι] [Fintype μ] in
theorem error_relation (hB : B *ᵥ p = 0)
    (hx : Deep I (x-a)) (hp : Deep (I^k) (values p x)) :
    Deep (I^(k+1)) (rows B a *ᵥ values p x) := by
  have he : rows B x *ᵥ values p x = 0 := by
    funext j
    have hh := congrArg (eval x) (congrFun hB j)
    simpa only [rows,values,mulVec,dotProduct,map_apply,Pi.zero_apply,map_sum,map_mul,map_zero]
      using hh
  have h : ∀ i, Deep I ((rows B a - rows B x) i) := by
    intro i j
    exact congruence _ (by rw [← neg_sub]; exact fun l => I.neg_mem (hx l))
  have hs := layer_apply h hp
  rwa [sub_mulVec,he,sub_zero] at hs

variable [DecidableEq κ]

theorem newton_step (hB : B *ᵥ p = 0)
    (hs : ∀ i, Deep I ((1 - linearization p a * U - V * rows B a : Matrix κ κ S) i))
    (hk : k ≠ 0) (hx : Deep I (x-a)) (hp : Deep (I^k) (values p x)) :
    Deep (I^(k+1)) (values p (x - U *ᵥ values p x)) := by
  have hv := deep_apply V (error_relation hB hx hp)
  have he := layer_apply hs hp
  rw [sub_mulVec,sub_mulVec,one_mulVec,← mulVec_mulVec,← mulVec_mulVec] at he
  have hd := deep_add he hv
  rw [sub_add_cancel] at hd
  let y := U *ᵥ values p x
  have hy : Deep (I^k) (-y) := fun i => (I^k).neg_mem (deep_apply U hp i)
  have ht : Deep (I^(k+1))
      (values p (x + -y) - values p x - linearization p a *ᵥ (-y)) :=
    fun i => taylor (p i) hk hx hy
  rw [mulVec_neg,← sub_eq_add_neg] at ht
  have heq : values p (x-y) - values p x - -(linearization p a *ᵥ y)
      + (values p x - linearization p a *ᵥ y) = values p (x-y) := by abel
  rw [← heq]
  exact deep_add ht hd

theorem lift_all (hB : B *ᵥ p = 0)
    (hs : ∀ i, Deep I ((1 - linearization p a * U - V * rows B a : Matrix κ κ S) i))
    (hp : Deep I (values p a)) (r : ℕ) :
    ∃ x : ι → S, Deep I (x-a) ∧ Deep (I^(r+1)) (values p x) := by
  induction r with
  | zero =>
    rw [zero_add,pow_one]
    exact ⟨a,by intro i; simp,hp⟩
  | succ r ih =>
    obtain ⟨x,hx,he⟩ := ih
    refine ⟨_,?_,newton_step hB hs (by omega) hx he⟩
    rw [sub_right_comm]
    exact deep_sub hx (near (deep_apply U he) (by omega))

#print axioms error_relation
#print axioms newton_step
#print axioms lift_all

end WeightProof.Incidence
