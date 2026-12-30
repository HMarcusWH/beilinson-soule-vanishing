module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace BeilinsonSoule.Enlargement

open Module LinearMap

/-!
The energy calculation for marked tuples on page 4 of the finite-enlargement
note. It is enough that each tuple can reach its own orientation reversal.
No transitivity between different components is needed.
-/

variable {C I : Type*}

theorem square_sum_zero [Fintype I] (v : I → ℚ)
    (h : ∑ i, v i ^ 2 = 0) (i : I) : v i = 0 := by
  have h' := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun j => v j ^ 2) (fun j _ => sq_nonneg (v j))).mp h i (Finset.mem_univ _)
  exact (sq_eq_zero_iff).mp h'

theorem permutation_energy [Fintype C] (s : C ≃ C) (f : C → ℚ) :
    ∑ c, (f c - f (s c)) ^ 2 = 2 * ∑ c, f c * (f c - f (s c)) := by
  have hinv : ∑ c, f (s c) ^ 2 = ∑ c, f c ^ 2 := s.sum_comp (fun a => f a ^ 2)
  calc
    _ = ∑ c, (2 * (f c * (f c - f (s c))) + f (s c) ^ 2 - f c ^ 2) := by
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hinv,
        add_sub_cancel_right, Finset.mul_sum]

/-- Vanishing of the unnormalised Laplacian forces every transport difference
to vanish, even when the list is not closed under inversion. -/
theorem harmonic_invariant [Fintype C] [Fintype I] (s : I → C ≃ C) (f : C → ℚ)
    (harm : ∀ c, ∑ i, (f c - f (s i c)) = 0) (i : I) (c : C) :
    f c = f (s i c) := by
  have h : ∑ j, ∑ a, (f a - f (s j a)) ^ 2 = 0 := by
    simp_rw [permutation_energy]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, harm]
    simp
  have each : ∀ j, 0 ≤ ∑ a, (f a - f (s j a)) ^ 2 :=
    fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => each j)).mp h i
    (Finset.mem_univ _)
  exact sub_eq_zero.mp (square_sum_zero (fun a => f a - f (s i a)) hi c)

/-- Undirected reachability for the transport graph on marked tuples. -/
def Linked (s : I → C ≃ C) : C → C → Prop :=
  Relation.EqvGen (fun a b => ∃ i, s i a = b)

theorem invariant_linked (s : I → C ≃ C) (f : C → ℚ)
    (hinv : ∀ i c, f c = f (s i c)) {a b : C} (h : Linked s a b) :
    f a = f b := by
  induction h with
  | rel x y e =>
    obtain ⟨i, rfl⟩ := e
    exact hinv i x
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem signed_harmonic_zero [Fintype C] [Fintype I]
    (s : I → C ≃ C) (f : C → ℚ)
    (harm : ∀ c, ∑ i, (f c - f (s i c)) = 0)
    (rev : ∀ c, ∃ b, Linked s c b ∧ f b = -f c) : f = 0 := by
  funext c
  obtain ⟨b, hb, hsign⟩ := rev c
  have h := (invariant_linked s f (harmonic_invariant s f harm) hb).trans hsign
  change f c = 0
  linarith

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The linear map on oriented chains is injective once its coordinates
satisfy the marked formula and each sign change is reachable. -/
theorem signed_injective [Fintype C] [Fintype I]
    (s : I → C ≃ C) (coeff : V →ₗ[ℚ] (C → ℚ))
    (faithful : Function.Injective coeff) (L : V →ₗ[ℚ] V)
    (formula : ∀ v c, coeff (L v) c = ∑ i, (coeff v c - coeff v (s i c)))
    (rev : ∀ c, ∃ b, Linked s c b ∧ ∀ v, coeff v b = -coeff v c) :
    Function.Injective L := by
  intro u v huv
  have h : L (u-v) = 0 := by rw [map_sub, huv, sub_self]
  have h0 : coeff (u-v) = 0 := by
    apply signed_harmonic_zero s
    · intro c
      rw [← formula, h, map_zero]
      rfl
    · intro c
      obtain ⟨b,hb,hb'⟩ := rev c
      exact ⟨b,hb,hb' _⟩
  apply sub_eq_zero.mp
  apply faithful
  rwa [map_zero]

end BeilinsonSoule.Enlargement
