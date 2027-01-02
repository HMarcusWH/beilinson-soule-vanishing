import TraceEigen

/-!
A finite word test for infinite coefficient dimension. Roots retain repeated simple factors in positive characteristic.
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

theorem eigen_finite {t : G} {x : F} (h : Limited k f) (hx : x ∈ (f t).val.charpoly.roots) :
    Module.Finite k (Algebra.adjoin k ({x} : Set F)) := by
  obtain ⟨A,hA,hf⟩ := h
  obtain ⟨v,hv,he⟩ := eigenvector hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let B := Submodule.span k (Set.range fun j => v j * (v i)⁻¹)
  have hB : B.FG := Submodule.fg_span (Set.finite_range _)
  apply power_finite (hA.mul hB)
  intro a
  have hh := congrFun (powers he a) i
  rw [Pi.smul_apply,smul_eq_mul] at hh
  have hw : x ^ a = ((f (t^a)).val *ᵥ v) i * (v i)⁻¹ := by rw [hh,mul_inv_cancel_right₀ hi]
  rw [hw,Matrix.mulVec,dotProduct,Finset.sum_mul]
  apply Submodule.sum_mem
  intro j _
  rw [mul_assoc]
  exact Submodule.mul_mem_mul (hf _ _ _) (Submodule.subset_span (Set.mem_range_self j))

theorem all_roots [IsAlgClosed k] (h : Limited k f) (S : Set G) (a : ℕ) :
    ConstantRoots k f S a :=
  fun _ _ _ hx => scalar_of_finite (eigen_finite h hx)

theorem criterion [IsAlgClosed F] [IsAlgClosed k] (hs : S.Finite)
    (hg : Subgroup.closure S = ⊤) :
    Limited k f ↔ ConstantRoots k f S (2*(n*n)-1) :=
  ⟨fun h => all_roots h _ _,root_bound hs hg⟩

theorem eigen_witness [IsAlgClosed F] [IsAlgClosed k]
    (hs : S.Finite) (hg : Subgroup.closure S = ⊤)
    (hd : 0 < d) (hk : Vanishes k q d) (x : Hom G d) (hx : detect q f x ≠ 0) :
    ∃ t ∈ ball S (2*(n*n)-1), ∃ y ∈ (f t).val.charpoly.roots, ¬ Over k y := by
  by_contra! hh
  exact hx (vanishes (root_bound hs hg (k := k) hh) hd hk x)

#print axioms eigen_finite
#print axioms all_roots
#print axioms criterion
#print axioms eigen_witness

end WeightProof.TraceWords
