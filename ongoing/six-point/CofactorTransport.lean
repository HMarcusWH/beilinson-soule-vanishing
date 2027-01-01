import HornEigenWord

/-!
Carry the omitted minor with a second matrix. It only contributes its determinant.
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


variable {x : Fin (m+1) → Fin m → F} {i : Fin (m+1)} {S T : Fin (m+1) → Set (Fin m → F)}
    {A B : Matrix (Fin m) (Fin m) F}

theorem minor_change (B : Matrix (Fin m) (Fin m) F)
    (x : Fin (m+1) → Fin m → F) (i : Fin (m+1)) :
    minor (fun j => B *ᵥ x j) i = B.det * minor x i := by
  let X := Matrix.of fun j => x (i.succAbove j)
  have he : Matrix.of (fun j => B *ᵥ x (i.succAbove j)) = X * Bᵀ := by
    ext a b
    simp only [X,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,mulVec,dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [minor,he,det_mul,det_transpose,mul_comm]
  rfl

theorem two_matrices (hx : ∀ j, x j ∈ S j)
    (hA : ∀ v ∈ S i, A *ᵥ v ∈ T i)
    (hB : ∀ j, j ≠ i → ∀ v ∈ S j, B *ᵥ v ∈ T j) :
    B.det • (A *ᵥ term x i) ∈ vectors T := by
  let y (j : Fin (m+1)) := B *ᵥ x j
  refine ⟨Function.update y i (A *ᵥ x i),?_,i,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact hA _ (hx _)
    · rw [Function.update_of_ne hj]
      exact hB j hj _ (hx _)
  rw [term,replace_minor,Function.update_self,term,mulVec_smul,smul_smul]
  unfold y
  rw [minor_change]
  congr 1
  ring

def InBase (R : Type) [CommRing R] [Algebra R F]
    (B : Matrix (Fin m) (Fin m) F) : Prop :=
  ∃ c : R, algebraMap R F c * B.det = 1

variable (R : Type) [CommRing R] [Algebra R F]

theorem two_term (hx : ∀ j, x j ∈ S j)
    (hA : ∀ v ∈ S i, A *ᵥ v ∈ T i)
    (hB : ∀ j, j ≠ i → ∀ v ∈ S j, B *ᵥ v ∈ T j) (hb : InBase R B) :
    A *ᵥ term x i ∈ lattice R T := by
  obtain ⟨c,hc⟩ := hb
  have hh := (lattice R T).smul_mem c (Submodule.subset_span (two_matrices hx hA hB))
  change c • B.det • (A *ᵥ term x i) ∈ lattice R T at hh
  rw [← smul_assoc,Algebra.smul_def c B.det,hc,one_smul] at hh
  exact hh

#print axioms minor_change
#print axioms two_matrices
#print axioms two_term

end WeightProof.Cofactor
