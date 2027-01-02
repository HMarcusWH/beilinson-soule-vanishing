import TraceBlocks

/-!
All eigenvalues of a representation with bounded entries are algebraic over the coefficient field.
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

theorem power_finite {x : F} {A : Submodule k F} (hf : A.FG)
    (h : ∀ a : ℕ, x^a ∈ A) : Module.Finite k (Algebra.adjoin k ({x} : Set F)) := by
  apply (Submodule.fg_iff_finiteDimensional (Algebra.adjoin k ({x} : Set F)).toSubmodule).mp
  apply Coefficients.finite_sub _ hf
  rw [Algebra.adjoin_eq_span]
  refine Submodule.span_le.mpr ?_
  have he : Submonoid.closure ({x} : Set F) ≤ Submonoid.powers x :=
    Submonoid.closure_le.mpr (Set.singleton_subset_iff.mpr (Submonoid.mem_powers _))
  intro y hy
  obtain ⟨a,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (he hy)
  exact h a

theorem scalar_of_finite [IsAlgClosed k] {x : F}
    (h : Module.Finite k (Algebra.adjoin k ({x} : Set F))) : Over k x := by
  let L := Algebra.adjoin k ({x} : Set F)
  let : Algebra.IsIntegral k L := Algebra.IsIntegral.of_finite k L
  let v : L := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).surjective v
  exact ⟨a,congrArg (fun y : L => y.val) ha⟩

theorem eigenvector {M : Mat F n} {x : F} (hx : x ∈ M.charpoly.roots) :
    ∃ v, v ≠ 0 ∧ M *ᵥ v = x • v := by
  have he := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hx
  rw [Polynomial.IsRoot.def,eval_charpoly] at he
  obtain ⟨v,hv,hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hs : Matrix.scalar (Fin n) x = x • (1 : Mat F n) := by
    ext i j
    simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
  rw [sub_mulVec,hs,Matrix.smul_mulVec,one_mulVec,sub_eq_zero] at hw
  exact ⟨v,hv,hw.symm⟩

theorem powers {x : F} {v : Vec F n} {t : G} (h : (f t).val *ᵥ v = x • v) (a : ℕ) :
    (f (t^a)).val *ᵥ v = x^a • v := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,map_mul,Units.val_mul,← mulVec_mulVec,h,mulVec_smul,ih,smul_smul,pow_succ']

#print axioms power_finite
#print axioms scalar_of_finite
#print axioms eigenvector
#print axioms powers

end WeightProof.TraceWords
