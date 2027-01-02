import WordFlag

/-!
For some pairs every face is irreducible. If each face identification
also respects a common added arrow, one pair of the original rank suffices.
We work in frames where the added arrow is the identity.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I V : Type} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- Use a constant identity list as a second reference. It is fixed under
the change of basis, so a relation on differences suffices. -/
theorem conjugate_eq {A B : I → V ≃ₗ[k] V} (s : V ≃ₗ[k] V)
    (h : ∀ j x, B j (s x) = s (A j x)) : diagram B = diagram A := by
  let R : I → V ≃ₗ[k] V := fun _ => LinearEquiv.refl k V
  have hc : common R A R B s.toLinearMap s.toLinearMap := by
    refine ⟨s.injective,s.injective,fun j => ⟨fun _ => rfl,h j,fun w => ?_⟩⟩
    exact ⟨_,s.apply_symm_apply _⟩
  exact sub_left_inj.mp (common_eq hc)

def ConjugateFaces (A B : I → V ≃ₗ[k] V) : Prop :=
  ∀ i, ∃ s : V ≃ₗ[k] V, ∀ j, j ≠ i → ∀ x, B j (s x) = s (A j x)

variable {A B : I → V ≃ₗ[k] V}

theorem conjugate_side (h : ConjugateFaces A B) (i : I) (r : I → Option I)
    (hr : ∀ a, r a ≠ some i) :
    diagram (addArrow B ∘ r) = diagram (addArrow A ∘ r) := by
  obtain ⟨s,hs⟩ := h i
  apply conjugate_eq s
  intro j x
  simp only [Function.comp_apply]
  cases he : r j with
  | none => rfl
  | some a => exact hs a (fun e => hr j (by rw [he,e])) x

theorem conjugate_boundary {n : ℕ} {A B : Fin n → V ≃ₗ[k] V} (h : ConjugateFaces A B) :
    deletionSum (addArrow B ∘ number) - deletionSum (addArrow A ∘ number) =
      diagram B - diagram A := by
  have old : number ∘ (0 : Fin (n+1)).succAbove = some := by
    funext a
    simp [number]
  unfold deletionSum
  rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  have sides (i : Fin n) := conjugate_side h i (number ∘ i.succ.succAbove) (number_avoid i)
  simp only [Function.comp_assoc,sides,sub_self,Finset.sum_const_zero,add_zero,old,
    Fin.val_zero,pow_zero,one_smul]
  rfl

#print axioms conjugate_eq
#print axioms conjugate_side
#print axioms conjugate_boundary

end WeightProof.Recognizable
