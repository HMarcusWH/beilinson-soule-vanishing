module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Matrix
import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace WeightProof.Modular


open Matrix

variable {m : ℕ}

def asUnit (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) : SquareGL ℤ m :=
  let std := Pi.basisFun ℤ (Fin m)
  ⟨std.toMatrix b,b.toMatrix std,
    by rw [Module.Basis.toMatrix_mul_toMatrix,Module.Basis.toMatrix_self],
    by rw [Module.Basis.toMatrix_mul_toMatrix,Module.Basis.toMatrix_self]⟩

theorem asUnit_apply (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (i j : Fin m) :
    (asUnit b).val i j = b j i := by
  exact Pi.basisFun_repr ℤ _ (b j) i

theorem smith (B : Mat ℤ m) (hB : Function.Injective (Matrix.mulVecLin B)) :
    ∃ (P Q : SquareGL ℤ m) (d : Fin m → ℤ),
      (∀ j, d j ≠ 0) ∧ B * P.val = Q.val * diagonal d := by
  let e := LinearEquiv.ofInjective (Matrix.mulVecLin B) hB
  obtain ⟨b,d,c,h⟩ := Submodule.exists_smith_normal_form_of_rank_eq
    (Pi.basisFun ℤ (Fin m)) e.finrank_eq.symm
  let a := c.map e.symm
  refine ⟨asUnit a,asUnit b,d,?_,?_⟩
  · intro j hz
    have hc := h j
    rw [hz,zero_smul] at hc
    exact c.ne_zero j (Subtype.ext hc)
  · ext i j
    have ha : (Matrix.mulVecLin B) (a j) = (c j).val :=
      LinearEquiv.ofInjective_symm_apply (h := hB) (Matrix.mulVecLin B) (c j)
    rw [h] at ha
    rw [Matrix.mul_diagonal,asUnit_apply,mul_comm]
    have h' := congrFun ha i
    simpa only [Matrix.mul_apply,asUnit_apply,Matrix.mulVecLin_apply,Matrix.mulVec,
      dotProduct,Pi.smul_apply,smul_eq_mul] using h'

theorem prime_part {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p ≠ 1) :
    ∃ n : ℕ, ∃ b : ℤ, ¬ (p:ℤ) ∣ b ∧ a = (p:ℤ)^n * b := by
  obtain ⟨n,k,hk,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Int.natAbs_ne_zero.mpr ha) p hp
  have hn : ¬ (p:ℤ) ∣ (k:ℤ) := by exact_mod_cast hk
  have e' : |a| = (p:ℤ)^n * k := by
    rw [← Int.natCast_natAbs,e,Nat.cast_mul,Nat.cast_pow]
  rcases le_total 0 a with h|h
  · exact ⟨n,k,hn,(abs_of_nonneg h).symm.trans e'⟩
  · rw [abs_of_nonpos h] at e'
    exact ⟨n,-(k:ℤ),by simpa using hn,by rw [mul_neg,← e',neg_neg]⟩

theorem smith_prime (B : Mat ℤ m) (hB : Function.Injective (Matrix.mulVecLin B))
    {p : ℕ} (hp : p ≠ 1) :
    ∃ (P Q : SquareGL ℤ m) (v : Fin m → ℕ) (u : Fin m → ℤ),
      (∀ j, ¬ (p:ℤ) ∣ u j) ∧
        B * P.val = Q.val * diagonal (fun i => (p:ℤ) ^ v i * u i) := by
  obtain ⟨P,Q,d,h,h'⟩ := smith B hB
  choose v u hu eq using fun i => prime_part (h i) hp
  exact ⟨P,Q,v,u,hu, by rw [← funext eq,h']⟩

end WeightProof.Modular
