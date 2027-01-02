import CofactorTransport

/-!
All but one transported set suffices when each omitted minor has a transporter.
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
    {S T : Fin (m+1) → Set (Fin m → F)} {A : Mat F m}

def Except (S T : Fin d → Set (Fin m → F)) (i : Fin d) (A : Mat F m) : Prop :=
  ∀ j, j ≠ i → ∀ v ∈ S j, A *ᵥ v ∈ T j

theorem shift (i : Fin (m+1)) (h : Except S T i A)
    (ht : ∀ j, ∃ B, Except S T j B ∧ InBase R B)
    (v : Fin m → F) (hv : v ∈ lattice R S) :
    A *ᵥ v ∈ lattice R T := by
  unfold lattice at hv
  induction hv using Submodule.span_induction with
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add v w _ _ e f => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ e f
  | smul a v _ e => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a e
  | mem v hv =>
    obtain ⟨x,hx,j,rfl⟩ := hv
    have hh (j) (hj : j ≠ i) : A *ᵥ term x j ∈ lattice R T := by
      obtain ⟨B,hB,hb⟩ := ht j
      exact two_term R hx (h j hj) hB hb
    by_cases hj : j = i
    · subst j
      rw [avoid,mulVec_neg,mulVec_sum]
      apply Submodule.neg_mem
      apply Submodule.sum_mem
      intro j hj
      exact hh j (Finset.mem_erase.mp hj).1
    · exact hh _ hj

theorem shift_more {S T : Fin d → Set (Fin m → F)}
    {A : Mat F m} (e : Fin (m+1) ↪ Fin d) (i : Fin d) (h : Except S T i A)
    (ht : ∀ j, ∃ B, Except S T j B ∧ InBase R B)
    (v : Fin m → F) (hv : v ∈ lattice R (S ∘ e)) :
    A *ᵥ v ∈ lattice R (T ∘ e) := by
  have he (j) : ∃ B, Except (S ∘ e) (T ∘ e) j B ∧ InBase R B := by
    obtain ⟨B,hB,hb⟩ := ht (e j)
    exact ⟨B,fun k hk => hB _ (e.injective.ne hk),hb⟩
  by_cases hh : ∃ k, e k = i
  · obtain ⟨k,rfl⟩ := hh
    exact shift R k (fun j hj => h _ (e.injective.ne hj)) he v hv
  · exact shift R 0 (fun j _ => h _ (fun h => hh ⟨j,h⟩)) he v hv

#print axioms shift
#print axioms shift_more

end WeightProof.Cofactor
