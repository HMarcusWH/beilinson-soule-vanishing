module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Module

/-!
Conjugation identifies the two ends of the correspondence in reverse
order. Passage to the negative eigenspace uses rational coefficients.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.Reversal

variable {G : Type} [Group G] {a t : G}

theorem bridge (h : a*t*a⁻¹ = t⁻¹) : t*(a*t) = a := by
  calc
    _ = t*(a*t*a⁻¹)*a := by group
    _ = _ := by rw [h];group

theorem square (h : a*t*a⁻¹ = t⁻¹) : (a*t)*(a*t) = a*a := by
  rw [mul_assoc,bridge h]

theorem exchange (h : a*t*a⁻¹ = t⁻¹) (g : G) :
    (a*t)*g*(a*t)⁻¹ = a*(t*g*t⁻¹)*a⁻¹ ∧
    t*((a*t)*g*(a*t)⁻¹)*t⁻¹ = a*g*a⁻¹ := by
  constructor
  · group
  · calc
      _ = (t*(a*t))*g*(t*(a*t))⁻¹ := by group
      _ = _ := by rw [bridge h]

variable {V Y M : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup Y] [Module ℚ Y] [AddCommGroup M] [Module ℚ M]

def odd (τ : V →ₗ[ℚ] V) (x : V) := (2⁻¹:ℚ) • (x - τ x)

theorem negative {τ : V →ₗ[ℚ] V} (inv : ∀ x, τ (τ x) = x) (x : V) :
    τ (odd τ x) = - odd τ x := by
  rw [odd,map_smul,map_sub,inv]
  module

theorem retain {p τv : V →ₗ[ℚ] Y} {τ : V →ₗ[ℚ] V}
    (inv : ∀ x, τ (τ x) = x) (flip : ∀ x, p (τ x) = τv x)
    {φ : V →ₗ[ℚ] M} (value : ∀ x, p x = τv x → φ (- τ x) = φ x)
    {x : V} (h : p x = τv x) :
    τ (odd τ x) = -odd τ x ∧ p (odd τ x) = 0 ∧ τv (odd τ x) = 0 ∧
      φ (odd τ x) = φ x := by
  have n := negative inv x
  have z : p (odd τ x) = 0 := by rw [odd,map_smul,map_sub,flip,h,sub_self,smul_zero]
  have e := value x h
  rw [map_neg] at e
  refine ⟨n,z,?_,?_⟩
  · rw [← flip,n,map_neg,z,neg_zero]
  · rw [odd,map_smul,map_sub,sub_eq_add_neg,e]
    module

end BeilinsonSoule.Reversal
