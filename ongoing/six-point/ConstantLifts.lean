import ConstantDensity

/-!
On a simple space of constants, extend the coordinate projections to separate vectors after scalar extension.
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


variable (F : Type) [Field F] [Algebra k F] [Module F V] [IsScalarTower k F V]

def lifts (L : Submodule k V) : Subalgebra k (Module.End k L) where
  carrier := {t | ∃ T : Module.End F V, ∀ v : L, T v.val = (t v).val}
  one_mem' := ⟨1,fun v => rfl⟩
  mul_mem' := by
    rintro a b ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨A * B,fun v => ?_⟩
    change A (B v.val) = (a (b v)).val
    rw [hB,hA]
  zero_mem' := ⟨0,fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨A+B,fun v => ?_⟩
    change A v.val + B v.val = (a v).val + (b v).val
    rw [hA,hB]
  algebraMap_mem' := by
    intro c
    refine ⟨(algebraMap k F c) • (1 : Module.End F V),fun v => ?_⟩
    exact IsScalarTower.algebraMap_smul F c v.val

theorem independent [IsAlgClosed k] (L : Submodule k V)
    [FiniteDimensional k L] [IsSimpleModule (lifts F L) L]
    (b : Basis (Fin m) k L) :
    LinearIndependent F (fun i => (b i).val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let t : Module.End k L := b.constr k (fun j => if i = j then b i else 0)
  obtain ⟨a,ha⟩ := density (A := lifts F L) t (Finset.univ.image b)
  obtain ⟨T,hT⟩ := a.prop
  have he (j) : T (b j).val = if i = j then (b i).val else 0 := by
    rw [hT]
    change (a • (b j)).val = _
    rw [← ha _ (Finset.mem_image_of_mem b (Finset.mem_univ _))]
    by_cases h : i = j <;> simp [t,h,eq_comm]
  have hu := congrArg T hc
  simp only [map_sum,map_smul,he, map_zero,smul_ite,smul_zero] at hu
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _),smul_eq_zero] at hu
  exact hu.resolve_right (fun h => b.ne_zero i (Subtype.ext h))

#print axioms independent

end WeightProof.Constants
