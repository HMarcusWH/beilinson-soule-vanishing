module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace BeilinsonSoule.Enlargement

open Module LinearMap

/-! Dimension bound after applying a translation-invariant additive label.
All hypotheses on labels are explicit. The arithmetic program constructs the
labels using mod-two evaluations on square fillings. -/

variable {K V E G I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup E]

theorem labeled_terms {T : Type*} [Fintype T]
    (label : E →+ V) (act : G → E → E)
    (unchanged : ∀ g x, label (act g x) = label x)
    (old : J → E) (extra : I → E) (zeroOld : ∀ j, label (old j) = 0)
    (words : T → J ⊕ I) (shift : T → G) (m : T → ℤ) :
    label (∑ t, m t • act (shift t) (Sum.elim old extra (words t))) ∈
      Submodule.span K (Set.range (fun i => label (extra i))) := by
  rw [map_sum]
  apply Submodule.sum_mem
  intro t _
  rw [map_zsmul, unchanged]
  rw [← Int.cast_smul_eq_zsmul K]
  apply Submodule.smul_mem
  cases words t with
  | inl j =>
    simp only [Sum.elim_inl, zeroOld]
    exact Submodule.zero_mem _
  | inr i =>
    exact Submodule.subset_span (Set.mem_range_self i)

theorem label_lower_bound [FiniteDimensional K V] [Fintype I]
    (labels : I → V) (covers : ∀ v : V, v ∈ Submodule.span K (Set.range labels)) :
    finrank K V ≤ Fintype.card I := by
  have top : Submodule.span K (Set.range labels) = ⊤ := by
    exact top_unique fun v _ => covers v
  exact finrank_le_of_span_eq_top top

end BeilinsonSoule.Enlargement
