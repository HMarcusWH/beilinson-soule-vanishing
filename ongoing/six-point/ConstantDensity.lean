import CofactorModule
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic

/-!
A finite list in a simple module admits every linear transformation by action of a single algebra element.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Constants

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


theorem density {A : Type} [Ring A] [Algebra k A] [Module A V] [IsScalarTower k A V]
    [IsSimpleModule A V] [FiniteDimensional k V] [IsAlgClosed k]
    (T : Module.End k V) (s : Finset V) :
    ∃ a : A, ∀ x ∈ s, T x = a • x := by
  let f : Module.End (Module.End A V) V :=
    { toFun := T
      map_add' := map_add T
      map_smul' := by
        intro a x
        obtain ⟨r,rfl⟩ :=
          (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).surjective a
        change T (r • x) = r • T x
        exact map_smul T r x }
  exact jacobson_density f s

#print axioms density

end WeightProof.Constants
