module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality
public import WeightProof.Finite

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof

/-!
Over an integral extension of a finite ring every finite collection of
entries, including those of the inverse matrices, lies in a finite subring.
This gives simultaneous vanishing in all positive K-degrees.
-/

open scoped Classical

variable (k : Type) [CommRing k] [Finite k]
    {R : Type} [CommRing R] [Algebra k R] [Algebra.IsIntegral k R]

include k in
theorem finite_entries (S : Finset R) :
    ∃ B : Subalgebra k R, Finite B ∧ ∀ x ∈ S, x ∈ B := by
  let B := Algebra.adjoin k (S : Set R)
  have gen : Module.Finite k B :=
    Algebra.finite_adjoin_of_finite_of_isIntegral S.finite_toSet
      (fun x _ => Algebra.IsIntegral.isIntegral x)
  exact ⟨B, Module.finite_of_finite k, fun _ h => Algebra.subset_adjoin h⟩

include k in
theorem locally_finite_GL (r : ℕ) (S : Finset (SquareGL R r)) :
    Finite (Subgroup.closure (S : Set (SquareGL R r))) := by
  let U := Subgroup.closure (S : Set (SquareGL R r))
  let T := (Finset.univ : Finset (↥S × Bool × Fin r × Fin r)).image fun v =>
      (if v.2.1 then v.1.val else v.1.val⁻¹).val v.2.2.1 v.2.2.2
  obtain ⟨B, finite, full⟩ := finite_entries k T
  let inside (g : SquareGL R r) := ∀ i j, g.val i j ∈ B
  have one : inside 1 := by
    intro i j
    change (1 : Mat R r) i j ∈ B
    rw [Matrix.one_apply]
    split <;> simp
  have mul {g h : SquareGL R r} (hg : inside g) (hh : inside h) : inside (g*h) := by
    intro i j
    change (g.val * h.val) i j ∈ B
    rw [Matrix.mul_apply]
    exact B.sum_mem fun l _ => B.mul_mem (hg _ _) (hh _ _)
  have all {g : SquareGL R r} (hg : g ∈ U) : inside g ∧ inside g⁻¹ := by
    induction hg using Subgroup.closure_induction with
    | mem g hs =>
      constructor
      · intro i j
        exact full _ (Finset.mem_image.mpr ⟨(⟨g,hs⟩,true,i,j), Finset.mem_univ _,rfl⟩)
      · intro i j
        exact full _ (Finset.mem_image.mpr ⟨(⟨g,hs⟩,false,i,j), Finset.mem_univ _,rfl⟩)
    | one => exact ⟨one,by rw [inv_one]; exact one⟩
    | mul x y _ _ hx hy =>
      exact ⟨mul hx.1 hy.1, by rw [mul_inv_rev]; exact mul hy.2 hx.2⟩
    | inv x _ hx => exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩
  let read : U → Fin r → Fin r → B := fun g i j =>
    ⟨g.val.val i j,(all g.prop).1 i j⟩
  apply Finite.of_injective read
  intro g h e
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact congrArg Subtype.val (congrFun (congrFun e i) j)

include k in
theorem integral_test (R : Type) [CommRing R] [Algebra k R] [Algebra.IsIntegral k R]
    {d : ℕ} (hd : 0 < d) (q lower : ℕ) :
    Certificates.Test (PolyRep.operations R) d q lower :=
  locally_finite_test (locally_finite_GL k) hd _ q lower

end WeightProof
