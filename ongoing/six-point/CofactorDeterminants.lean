import CofactorArrows

/-!
Simultaneous determinant corrections cost only a finite scalar extension.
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


open WeightProof.TraceWords
variable {U : Fin d → Subgroup G} {p : Fin d → G} {t : G}

theorem finite_arrows (hd : 3 ≤ d) (hu : ∀ i, Finite (U i)) (h1 : (1:G) ∈ arrows U p) :
    (arrows U p).Finite := by
  refine Set.Finite.subset
    (Set.finite_iUnion (fun j => (show (U j : Set G).Finite from @Set.toFinite _ _ (hu j)))) ?_
  exact fun _ ht => Set.mem_iUnion.mpr (neighbours hd h1 ht)

variable (k : Type) [Field k] [Algebra k F]

theorem det_integral {L : Subgroup G} [Finite L]
    (f : G →* Single F m) (ht : t ∈ L) :
    IsIntegral k (f t).val.det := by
  let A := Submodule.span k (Set.range fun s : L => (f s.val).val.det)
  have he : Module.Finite k (Algebra.adjoin k ({(f t).val.det} : Set F)) := by
    refine power_finite (A := A) (Submodule.fg_span (Set.finite_range _)) ?_
    intro a
    apply Submodule.subset_span
    refine ⟨⟨t^a,L.pow_mem ht a⟩,?_⟩
    change (f (t^a)).val.det = _
    rw [map_pow,← det_pow]
    exact congrArg Matrix.det (map_pow (Units.coeHom _) (f t) a)
  let E := Algebra.adjoin k ({(f t).val.det} : Set F)
  let x : E := ⟨_,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  exact (IsIntegral.of_finite k x).map E.val

theorem determinant_field (hd : 3 ≤ d) (hu : ∀ i, Finite (U i))
    (h1 : (1:G) ∈ arrows U p) (f : G →* Single F m) :
    ∃ K : IntermediateField k F, Module.Finite k K ∧
      ∀ t ∈ arrows U p, InBase K (f t).val ∧ InBase K (f t⁻¹).val := by
  let D := (fun t => (f t).val.det) '' (arrows U p)
  have : Finite D := ((finite_arrows hd hu h1).image _).to_subtype
  have he : ∀ x ∈ D, IsIntegral k x := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨j,hj⟩ := neighbours hd h1 ht
    let : Finite (U j) := hu j
    exact det_integral k f hj
  let K := IntermediateField.adjoin k D
  refine ⟨K,IntermediateField.finiteDimensional_adjoin he,fun t ht => ?_⟩
  have hh : (f t).val.det ∈ K := IntermediateField.subset_adjoin k D (Set.mem_image_of_mem _ ht)
  let y : K := ⟨(f t).val.det,hh⟩
  have hy : (f t).val.det * (f t⁻¹).val.det = 1 := by
    rw [← det_mul,← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one,det_one]
  refine ⟨⟨y⁻¹,?_⟩,⟨y,hy⟩⟩
  change ((f t).val.det)⁻¹ * (f t).val.det = 1
  exact inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one hy)

#print axioms finite_arrows
#print axioms det_integral
#print axioms determinant_field

end WeightProof.Cofactor
