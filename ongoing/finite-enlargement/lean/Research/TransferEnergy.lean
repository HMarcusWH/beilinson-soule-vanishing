module

public import Research.PrismFill

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace BeilinsonSoule.Enlargement

open Module LinearMap

/-! The finite-dimensional transfer argument in terms of actual lifted
coefficients. The norm, pairing and conjugacy identities are hypotheses.
Each pair of lifts can have a different covering degree. -/

variable {V U I C : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] [Module ℚ U]

theorem lift_energy [Fintype I] (p q : I → ℚ) (a b : ℚ)
    (hp : ∑ i, p i ^ 2 = a) (hq : ∑ i, q i ^ 2 = a)
    (hpq : ∑ i, p i * q i = b) :
    ∑ i, (p i - q i) ^ 2 = 2 * (a - b) := by
  calc
    _ = ∑ i, (p i ^ 2 + q i ^ 2 - 2 * (p i * q i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hp, hq, hpq]
      ring

/-- Combine the finite covers by summing their unnormalised differences.
The proof of invertibility uses all the coordinates of both lifts. -/
theorem reversed_transfer [FiniteDimensional ℚ V] [Fintype I]
    (cells : I → Type*) [∀ i, Fintype (cells i)]
    (coeff : V →ₗ[ℚ] (C → ℚ)) (faithful : Function.Injective coeff)
    (incl : V →ₗ[ℚ] U) (T : I → V →ₗ[ℚ] V) (degree : I → ℚ)
    (conjugate : ∀ i v, incl (T i v) = degree i • incl v)
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (p q : ∀ i, V → cells i → ℚ)
    (hp : ∀ i v, ∑ a, p i v a ^ 2 = degree i * B v v)
    (hq : ∀ i v, ∑ a, q i v a ^ 2 = degree i * B v v)
    (adj : ∀ i v, ∑ a, p i v a * q i v a = B v (T i v))
    (cover : ∀ c, ∃ i, ∃ a : cells i, ∀ v, p i v a - q i v a = 2 * coeff v c)
    (z : V) : incl z = 0 := by
  let L : V →ₗ[ℚ] V := ∑ i, (degree i • LinearMap.id - T i)
  have applyL (v : V) : L v = ∑ i, (degree i • v - T i v) := by
    simp [L, LinearMap.sum_apply]
  have killed (v : V) : incl (L v) = 0 := by
    rw [applyL, map_sum]
    simp [conjugate]
  have detects (v : V) (h : L v = 0) : v = 0 := by
    have en (i : I) : ∑ a, (p i v a - q i v a) ^ 2 =
        2 * B v (degree i • v - T i v) := by
      have step := lift_energy (p i v) (q i v) _ _ (hp i v) (hq i v) (adj i v)
      rw [step, map_sub, map_smul, smul_eq_mul]
    have van : ∑ i, ∑ a, (p i v a - q i v a) ^ 2 = 0 := by
      simp_rw [en]
      rw [← Finset.mul_sum, ← map_sum, ← applyL, h, map_zero, mul_zero]
    have nn (i : I) : 0 ≤ ∑ a, (p i v a - q i v a) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply faithful
    rw [map_zero]
    funext c
    obtain ⟨i,a,r⟩ := cover c
    have vi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp van i
      (Finset.mem_univ _)
    have h0 := square_sum_zero (fun b => p i v b - q i v b) vi a
    change coeff v c = 0
    rw [r] at h0
    linarith
  have inj : Function.Injective L := by
    intro x y he
    apply sub_eq_zero.mp
    apply detects
    rw [map_sub, he, sub_self]
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective inj z
  exact hv ▸ killed v

end BeilinsonSoule.Enlargement
