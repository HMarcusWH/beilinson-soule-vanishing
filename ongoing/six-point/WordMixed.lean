import WordFinite

/-!
For a second, smaller filling, permit any mixture of old arrows on
a deletion. Repeated labels are intentional. The two-step hypothesis
implies the required equality in the rational common-quotient group.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I V : Type} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- Every length-|I| list from a proper subset of the doubled diagram
has unchanged class when the second copies are reset to the first. -/
def Mixed (A B : I → V ≃ₗ[k] V) : Prop :=
  ∀ (i : I) (r : I → I) (C : I → V ≃ₗ[k] V),
    (∀ a, r a ≠ i) → (∀ a, C a = A (r a) ∨ C a = B (r a)) →
    diagram C = diagram (A ∘ r)

variable {A B : I → V ≃ₗ[k] V} {L M : I → Submodule k V}

theorem mixed_of_layers (h : Layers A B L M) : Mixed A B := by
  intro i r C hr hc
  let X := fun a => (A (r a)).trans (A (r i)).symm
  have hn (a) : Neutral (L i) (X a) (X a) := by
    refine ⟨fun x hx => ?_,fun x hx => ?_,fun _ _ => rfl,fun x => ?_⟩
    · exact (h i _ (hr i)).2.1 _ ((h i _ (hr a)).1 _ hx)
    · exact (h i _ (hr a)).2.1 _ ((h i _ (hr i)).1 _ hx)
    · rw [sub_self]
      exact (L i).zero_mem
  let U := fun a => onPart (hn a)
  let t := (A (r i)).toLinearMap.comp (L i).subtype
  have ht (x : V) (hx : x ∈ M i) : x ∈ LinearMap.range t :=
    ⟨⟨_,(h i _ (hr i)).2.1 x hx⟩, (A (r i)).apply_symm_apply x⟩
  have ha (a : I) (x : L i) : A (r a) x = t (U a x) :=
    ((A (r i)).apply_symm_apply (A (r a) x)).symm
  have e : common U U (A ∘ r) C (L i).subtype t := by
    refine ⟨Subtype.val_injective, (A (r i)).injective.comp Subtype.val_injective,
      fun a => ⟨ha a,?_,?_⟩⟩
    · intro x
      rw [← ha]
      rcases hc a with he|he
      · rw [he]
        rfl
      · rw [he]
        exact (h i _ (hr a)).2.2.1 _ x.property
    · intro x
      apply ht
      rcases hc a with he|he
      · simp [he]
      · rw [he]
        exact (h i _ (hr a)).2.2.2 x
  exact sub_eq_zero.mp ((common_eq e).trans (sub_self _))

theorem mixed_of_short (h : ShortTest A B) : Mixed A B :=
  mixed_of_layers (test_layers (short_iff.mp h))

#print axioms mixed_of_layers
#print axioms mixed_of_short

end WeightProof.Recognizable
