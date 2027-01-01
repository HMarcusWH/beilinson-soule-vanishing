import CofactorSpan

/-!
A transformation preserving all but one of the finite sets preserves the whole module.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Cofactor

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


variable (R : Type) [CommRing R] [Algebra R F]
    {S : Fin (m+1) → Set (Fin m → F)} {A : Matrix (Fin m) (Fin m) F}

theorem move_term {i : Fin (m+1)} (h : ∀ v ∈ S i, A *ᵥ v ∈ S i)
    {x : Fin (m+1) → Fin m → F} (hx : ∀ j, x j ∈ S j) :
    A *ᵥ term x i ∈ lattice R S := by
  apply Submodule.subset_span
  refine ⟨Function.update x i (A *ᵥ x i),?_,i,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact h _ (hx _)
    · rw [Function.update_of_ne hj]
      exact hx j
  simp only [term,replace_minor,Function.update_self,mulVec_smul]

theorem invariant (i : Fin (m+1))
    (h : ∀ j, j ≠ i → ∀ v ∈ S j, A *ᵥ v ∈ S j)
    (v : Fin m → F) (hv : v ∈ lattice R S) :
    A *ᵥ v ∈ lattice R S := by
  unfold lattice at hv
  induction hv using Submodule.span_induction with
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add v w _ _ e f => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ e f
  | smul a v _ e => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a e
  | mem v hv =>
    obtain ⟨x,hx,j,rfl⟩ := hv
    by_cases hj : j = i
    · subst j
      rw [avoid,mulVec_neg,mulVec_sum]
      apply Submodule.neg_mem
      apply Submodule.sum_mem
      intro j hj
      exact move_term R (h j (Finset.mem_erase.mp hj).1) hx
    · exact move_term R (h j hj) hx

#print axioms move_term
#print axioms invariant

end WeightProof.Cofactor
