import PolarLeibniz

/-!
A scalar version of Spectral.step which forces the entire polynomial
to vanish above the rank. It applies to a single weight quotient.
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

variable {w : ℕ}

def RootLaw (n w : ℕ) (P : ℚ[X]) :=
  P.natDegree ≤ n ∧ P.coeff 0 = 0 ∧
  C ((2:ℚ)^w) * P.comp (-(X^2)) = (1+X)^n * P.comp (-X) + (1-X)^n * P

theorem root_step (h : n+1 ≠ w) {P : ℚ[X]} (hp : RootLaw (n+1) w P) :
    ∃ Q, P = (X+1)*Q ∧ RootLaw n w Q := by
  obtain ⟨hl,hz,he⟩ := hp
  have hd : X + 1 ∣ P := by
    rw [show (X + 1 : ℚ[X]) = X - C (-1) by simp,dvd_iff_isRoot,IsRoot]
    have e := congrArg (eval (-1)) he
    norm_num [eval_comp] at e
    exact e.resolve_left (Ne.symm h)
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨Q,hQ,?_,?_,?_⟩
  · by_cases hq : Q = 0
    · simp [hq]
    have hn : (X + 1 : ℚ[X]) ≠ 0 := by
      intro he
      simpa using congrArg (eval 0) he
    rw [hQ,natDegree_mul hn hq,show (X+1 : ℚ[X]).natDegree = 1 by simp] at hl
    omega
  · rw [hQ] at hz
    simpa using hz
  have ne : (-X^2 + 1 : ℚ[X]) ≠ 0 := by
    intro h'
    simpa using congrArg (eval 0) h'
  rw [hQ] at he
  simp only [mul_comp,add_comp,X_comp,one_comp,pow_succ _ n] at he
  apply mul_left_cancel₀ ne
  rw [← mul_assoc, mul_comm _ (C _),mul_assoc,he]
  ring

theorem root_zero (h : n < w) {P : ℚ[X]} (hp : RootLaw n w P) : P = 0 := by
  induction n generalizing P with
  | zero =>
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_zero]
    cases i with
    | zero => exact hp.2.1
    | succ i => exact coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt (Nat.succ_pos i))
  | succ n ih =>
    obtain ⟨Q,hQ,hq⟩ := root_step h.ne hp
    rw [hQ,ih (by omega) hq,mul_zero]

#print axioms root_step
#print axioms root_zero

end WeightProof.Polar
