import WordSwitch

/-!
For each omitted colour one may use a flag of any finite length.
The constructors strip off a common quotient one layer at a time.
The choices of first and second copies pull back to every layer.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I J V : Type} [Field k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- At each step both lists have the same subspaces at the two vertices
and induce identical maps on the quotients. -/
inductive Shared {k I : Type} [Field k] :
    ∀ {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      (I → V ≃ₗ[k] V) → (I → V ≃ₗ[k] V) → Prop where
  | same {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (A : I → V ≃ₗ[k] V) : Shared A A
  | step {V W : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      {A B : I → V ≃ₗ[k] V} {F G : I → W ≃ₗ[k] W} {s t : V →ₗ[k] W}
      (h : common A B F G s t) (u : Shared A B) : Shared F G

variable {A B : I → V ≃ₗ[k] V}

def chooseArrows (A B : I → V ≃ₗ[k] V) (r : J → I) (u : J → Prop) (j : J) : V ≃ₗ[k] V :=
  if u j then B (r j) else A (r j)

theorem shared_mixture (h : Shared A B) (r : J → I) (u : J → Prop) :
    diagram (chooseArrows A B r u) = diagram (A ∘ r) := by
  induction h with
  | same A =>
    have e : chooseArrows A A r u = A ∘ r := by
      funext a
      simp [chooseArrows]
    rw [e]
  | @step X Y _ _ _ _ _ _ P Q F G s t h _ ih =>
    have c : common (P ∘ r) (chooseArrows P Q r u) (F ∘ r) (chooseArrows F G r u) s t := by
      refine ⟨h.1,h.2.1,fun j => ⟨(h.2.2 (r j)).1,?_,?_⟩⟩
      · intro x
        by_cases e : u j
        · simpa only [chooseArrows,ite_eq_left e] using (h.2.2 (r j)).2.1 x
        · simpa only [chooseArrows,ite_eq_right e] using (h.2.2 (r j)).1 x
      · intro x
        by_cases e : u j
        · simpa only [chooseArrows,ite_eq_left e,Function.comp_apply] using (h.2.2 (r j)).2.2 x
        · simp [chooseArrows,e]
    exact sub_eq_zero.mp ((common_eq c).trans (sub_eq_zero.mpr ih))

def SharedFaces (A B : I → V ≃ₗ[k] V) : Prop :=
  ∀ i : I, Shared (A ∘ (Subtype.val : {j // j ≠ i} → I))
    (B ∘ (Subtype.val : {j // j ≠ i} → I))

theorem shared_faces_mixed (h : SharedFaces A B) : Mixed A B := by
  intro i r C hr hc
  let e : I → {j // j ≠ i} := fun a => ⟨r a,hr a⟩
  let u := fun a => C a = B (r a)
  have he : C = chooseArrows (A ∘ Subtype.val) (B ∘ Subtype.val) e u := by
    funext a
    change C a = if C a = B (r a) then B (r a) else A (r a)
    split
    · assumption
    · exact (hc a).resolve_right (by assumption)
  rw [he]
  exact shared_mixture (h i) e u

theorem flag_boundary {n : ℕ} {A B : Fin n → V ≃ₗ[k] V} (h : SharedFaces A B) :
    ∑ j : Fin n, (deletionSum (repeatAt A B j (j.val+1) ∘ number) -
      deletionSum (repeatAt A B j j.val ∘ number)) = diagram B - diagram A :=
  mixed_boundary (shared_faces_mixed h)

#print axioms shared_mixture
#print axioms shared_faces_mixed
#print axioms flag_boundary

end WeightProof.Recognizable
