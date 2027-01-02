import TraceCriterion

/-!
The eigenvalue test works over every base field. Adjoin all the short-word roots in one finite extension.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.TraceWords

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


open PolyRep WeightProof.Constants WeightProof.Coefficients
open scoped Pointwise

variable [Algebra k F] {f : G →* Single F n} {g : G →* Single F m}

variable {S : Set G} {a b : ℕ}

def AlgebraicRoots (k : Type) [Field k] [Algebra k F] (f : G →* Single F n)
    (S : Set G) (a : ℕ) : Prop :=
  ∀ s ∈ ball S a, ∀ x ∈ (f s).val.charpoly.roots, IsIntegral k x

theorem integral_eigen {t : G} {x : F} (h : Limited k f) (hx : x ∈ (f t).val.charpoly.roots) :
    IsIntegral k x := by
  let L := Algebra.adjoin k ({x} : Set F)
  have : Module.Finite k L := eigen_finite h hx
  let v : L := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  exact (IsIntegral.of_finite k v).map L.val

theorem limited_over [IsAlgClosed F] (hs : S.Finite)
    (hg : Subgroup.closure S = ⊤) (ht : AlgebraicRoots k f S (2*(n*n)-1)) :
    Limited k f := by
  let R := ⋃ t ∈ ball S (2*(n*n)-1), {x | x ∈ (f t).val.charpoly.roots}
  have hr : R.Finite := (finite_ball hs _).biUnion fun t _ => Multiset.finite_toSet _
  let : Finite R := hr
  let E := IntermediateField.adjoin k R
  have he : ∀ x ∈ R, IsIntegral k x := by
    intro x hx
    obtain ⟨t,hu,hx⟩ := Set.mem_iUnion₂.mp hx
    exact ht t hu x hx
  let : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin he
  have hh : ConstantRoots E f S (2*(n*n)-1) := by
    intro t hu x hx
    have hu' : x ∈ R := Set.mem_iUnion₂.mpr ⟨t,hu,hx⟩
    exact ⟨⟨x,IntermediateField.subset_adjoin k R hu'⟩,rfl⟩
  obtain ⟨A,hA,hf⟩ := root_bound hs hg hh
  exact ⟨A.restrictScalars k,hA.restrictScalars,hf⟩

theorem finite_test [IsAlgClosed F] (hs : S.Finite) (hg : Subgroup.closure S = ⊤) :
    Limited k f ↔ AlgebraicRoots k f S (2*(n*n)-1) :=
  ⟨fun h _ _ _ hx => integral_eigen h hx,limited_over hs hg⟩

#print axioms integral_eigen
#print axioms limited_over
#print axioms finite_test

end WeightProof.TraceWords
