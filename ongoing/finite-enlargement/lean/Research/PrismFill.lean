module

public import Research.MarkedEnergy
public import Research.CyclePrism

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace BeilinsonSoule.Enlargement

open Module LinearMap

/-!
A conditional filling theorem using the marked formula. The maps are on the
full chain groups. In particular no projection onto old rows occurs.
-/

variable {V W E U : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] [AddCommGroup E] [Module ℚ E]
  [AddCommGroup U] [Module ℚ U]

theorem signed_prism_fill {C I : Type*} [Fintype C] [Fintype I]
    (s : I → C ≃ C) (coeff : V →ₗ[ℚ] (C → ℚ))
    (faithful : Function.Injective coeff)
    (d : V →ₗ[ℚ] W) [FiniteDimensional ℚ (LinearMap.ker d)]
    (D : E →ₗ[ℚ] U) (includeOld : V →ₗ[ℚ] U)
    (P₄ : V →ₗ[ℚ] E) (P₃ : W →ₗ[ℚ] U) (L : V →ₗ[ℚ] V)
    (prism : ∀ v, D (P₄ v) = P₃ (d v) - includeOld (L v))
    (pres : ∀ v, d v = 0 → d (L v) = 0)
    (formula : ∀ v c, coeff (L v) c = ∑ i, (coeff v c - coeff v (s i c)))
    (rev : ∀ c, ∃ b, Linked s c b ∧ ∀ v, coeff v b = -coeff v c)
    (z : V) (hz : d z = 0) :
    ∃ x, d x = 0 ∧ L x = z ∧ D (-P₄ x) = includeOld z := by
  apply prism_fill d D includeOld P₄ P₃ L prism pres _ z hz
  intro v _ hv
  apply signed_injective s coeff faithful L formula rev
  rw [hv, map_zero]

/-- Passing to the quotient by boundaries kills the old class. -/
theorem killed_of_prism {T : Type*} [AddCommGroup T] [Module ℚ T]
    (D : E →ₗ[ℚ] U) (includeOld : V →ₗ[ℚ] U)
    (classes : U →ₗ[ℚ] T) (kills : ∀ y, classes (D y) = 0)
    (x : E) (z : V) (e : D (-x) = includeOld z) :
    classes (includeOld z) = 0 := by
  rw [← e]
  exact kills _

/-- Adding a translated closed coefficient changes no prescribed boundary. -/
theorem add_closed (d : V →ₗ[ℚ] W) (x y : V) (hy : d y = 0) :
    d (x + y) = d x := by rw [map_add, hy, add_zero]

/-- One step of the word elimination. If a column is a signed sum of right
translates of available columns then the associated coefficient can be
redistributed with no effect on any row. Closedness is preserved termwise. -/
theorem replace_column {I : Type*} [Fintype I]
    (d : V →ₗ[ℚ] W) (R : V →ₗ[ℚ] U)
    (A : I → V →ₗ[ℚ] U) (translate : I → V →ₗ[ℚ] V)
    (boundaryMap : I → W →ₗ[ℚ] W)
    (comm : ∀ i v, d (translate i v) = boundaryMap i (d v))
    (rel : ∀ v, R v = ∑ i, A i (translate i v)) (t : I → V)
    (x : V) (hx : d x = 0) :
    (∀ i, d (t i + translate i x) = d (t i)) ∧
      (∑ i, A i (t i + translate i x)) = (∑ i, A i (t i)) + R x := by
  constructor
  · intro i
    apply add_closed
    rw [comm, hx, map_zero]
  · simp only [map_add, Finset.sum_add_distrib, rel]

/-- An operation on a finite-dimensional source is killed after enlargement
if the associated difference operator is injective. -/
theorem kill_by_difference [FiniteDimensional ℚ V]
    (T : V →ₗ[ℚ] V) (incl : V →ₗ[ℚ] U)
    (transfer : ∀ v, incl (T v) = incl v)
    (no_fixed : ∀ v, T v = v → v = 0) (z : V) : incl z = 0 := by
  let L : V →ₗ[ℚ] V := LinearMap.id - T
  have inj : Function.Injective L := by
    intro x y he
    have e : L (x-y) = 0 := by rw [map_sub, he, sub_self]
    change (x-y) - T (x-y) = 0 at e
    exact sub_eq_zero.mp (no_fixed _ (sub_eq_zero.mp e).symm)
  obtain ⟨x, h⟩ := LinearMap.surjective_of_injective inj z
  rw [← h]
  change incl (x - T x) = 0
  rw [map_sub, transfer, sub_self]

end BeilinsonSoule.Enlargement
