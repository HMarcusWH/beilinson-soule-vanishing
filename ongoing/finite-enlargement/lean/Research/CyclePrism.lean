module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace BeilinsonSoule.Enlargement

open Module LinearMap

/-!
The relevant finite space is the kernel of the old boundary.  The identity
below is in the full new chain group, including cells outside the old slice.
-/

variable {V W E U : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] [AddCommGroup E] [Module ℚ E]
  [AddCommGroup U] [Module ℚ U]

theorem cycle_preimage (d : V →ₗ[ℚ] W) [FiniteDimensional ℚ (LinearMap.ker d)]
    (L : V →ₗ[ℚ] V) (pres : ∀ v, d v = 0 → d (L v) = 0)
    (inj : ∀ v, d v = 0 → L v = 0 → v = 0) (z : V) (hz : d z = 0) :
    ∃ x, d x = 0 ∧ L x = z := by
  let Z := LinearMap.ker d
  let T : Z →ₗ[ℚ] Z := L.restrict (fun v hv => pres v hv)
  have hi : Function.Injective T := by
    intro x y he
    have e : L x.val = L y.val := congrArg Subtype.val he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply inj
    · rw [map_sub, LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property,
        sub_self]
    · rw [map_sub, e, sub_self]
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hi ⟨z, hz⟩
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

/-- Only cycle injectivity is needed. It can be certified by exact ranks. -/
theorem prism_fill (d : V →ₗ[ℚ] W) [FiniteDimensional ℚ (LinearMap.ker d)]
    (D : E →ₗ[ℚ] U) (includeOld : V →ₗ[ℚ] U)
    (P₄ : V →ₗ[ℚ] E) (P₃ : W →ₗ[ℚ] U) (L : V →ₗ[ℚ] V)
    (prism : ∀ v, D (P₄ v) = P₃ (d v) - includeOld (L v))
    (pres : ∀ v, d v = 0 → d (L v) = 0)
    (inj : ∀ v, d v = 0 → L v = 0 → v = 0) (z : V) (hz : d z = 0) :
    ∃ x, d x = 0 ∧ L x = z ∧ D (-P₄ x) = includeOld z := by
  obtain ⟨x, hx, e⟩ := cycle_preimage d L pres inj z hz
  refine ⟨x, hx, e, ?_⟩
  rw [map_neg, prism, hx, map_zero, e, zero_sub, neg_neg]

/-- Check a denominator-cleared witness without division. -/
theorem prism_scaled (d : V →ₗ[ℚ] W)
    (D : E →ₗ[ℚ] U) (includeOld : V →ₗ[ℚ] U)
    (P₄ : V →ₗ[ℚ] E) (P₃ : W →ₗ[ℚ] U) (L : V →ₗ[ℚ] V)
    (prism : ∀ v, D (P₄ v) = P₃ (d v) - includeOld (L v))
    (x z : V) (m : ℚ) (hx : d x = 0) (e : L x = m • z) :
    D (-P₄ x) = m • includeOld z := by
  rw [map_neg, prism, hx, map_zero, e, map_smul, zero_sub, neg_neg]

end BeilinsonSoule.Enlargement
