import CofactorIdentity

/-!
A finitely generated common module and the identity allowing each colour to be omitted.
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
    (S : Fin (m+1) → Set (Fin m → F))

def vectors : Set (Fin m → F) :=
  {v | ∃ (x : Fin (m+1) → Fin m → F), (∀ i, x i ∈ S i) ∧ ∃ i, term x i = v}

def lattice : Submodule R (Fin m → F) := Submodule.span R (vectors S)

theorem finite_vectors (h : ∀ i, (S i).Finite) : (vectors S).Finite := by
  let : ∀ i, Finite (S i) := fun i => (h i).to_subtype
  let T : ((∀ i, S i) × Fin (m+1)) → Fin m → F :=
    fun p => term (fun i => (p.1 i).val) p.2
  apply (Set.finite_range T).subset
  rintro _ ⟨x,hx,i,rfl⟩
  exact ⟨⟨fun j => ⟨x j,hx j⟩,i⟩,rfl⟩

theorem finite_lattice (h : ∀ i, (S i).Finite) :
    (lattice R S).FG :=
  Submodule.fg_span (finite_vectors S h)

theorem standard (h : ∀ i, ∀ j : Fin m, Pi.single j 1 ∈ S i) (j : Fin m) :
    Pi.single j 1 ∈ lattice R S := by
  apply Submodule.subset_span
  refine ⟨Fin.cons (α := fun _ => Fin m → F) (Pi.single j 1) (fun k => Pi.single k 1),
    ?_,0,head _⟩
  intro i
  cases i using Fin.cases with
  | zero => exact h 0 j
  | succ k => simpa only [Fin.cons_succ] using h k.succ k

theorem avoid (i : Fin (m+1)) (x : Fin (m+1) → Fin m → F) :
    term x i = -∑ j ∈ Finset.univ.erase i, term x j := by
  rw [eq_neg_iff_add_eq_zero,add_comm,Finset.sum_erase_add _ _ (Finset.mem_univ _),vanish]

#print axioms finite_vectors
#print axioms finite_lattice
#print axioms standard
#print axioms avoid

end WeightProof.Cofactor
