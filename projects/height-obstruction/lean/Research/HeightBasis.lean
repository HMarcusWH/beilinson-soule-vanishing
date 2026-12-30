module

public import Research.HeightObstruction
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
Derivations in the coefficient field. We use the separating-basis argument
in gln's KahlerDifferentialsRank, replacing the finite-rank computation
by evaluation of the basis on generators, with no cardinality assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

open KaehlerDifferential

namespace BeilinsonSoule.Height

variable {F : Type*} [Field F] [CharZero F]

theorem extend_values {ι : Type*} {x : ι → F} (h : IsTranscendenceBasis ℚ x)
    (v : ι → F) : ∃ d : Derivation ℤ F F, ∀ i, d (x i) = v i := by
  classical
  let L := IntermediateField.adjoin ℚ (Set.range x)
  let y : ι → L := fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  let : Algebra (MvPolynomial ι ℚ) L := (MvPolynomial.aeval y).toRingHom.toAlgebra
  have cmp (p : MvPolynomial ι ℚ) :
      algebraMap L F (algebraMap (MvPolynomial ι ℚ) L p) = MvPolynomial.aeval x p := by
    change L.val (MvPolynomial.aeval y p) = _
    rw [← AlgHom.comp_apply,MvPolynomial.comp_aeval]
    rfl
  have : FaithfulSMul (MvPolynomial ι ℚ) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun p q e =>
      (algebraicIndependent_iff_injective_aeval.mp h.1)
        (by rw [← cmp,← cmp,e])
  have : IsFractionRing (MvPolynomial ι ℚ) L := by
    refine IsFractionRing.of_field _ _ fun t => ?_
    obtain ⟨p,q,e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x (t : F)).mp t.property
    refine ⟨p,q,Subtype.ext ?_⟩
    change (↑t : F) = algebraMap L F (algebraMap (MvPolynomial ι ℚ) L p /
      algebraMap (MvPolynomial ι ℚ) L q)
    rw [map_div₀,cmp,cmp]
    exact e
  have : Algebra.IsAlgebraic L F := h.isAlgebraic_field
  have : Algebra.FormallyEtale L F := Algebra.FormallyEtale.of_isSeparable L F
  have : Algebra.FormallyEtale (MvPolynomial ι ℚ) L :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors (MvPolynomial ι ℚ))
  let : Algebra (MvPolynomial ι ℚ) F := (MvPolynomial.aeval x).toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial ι ℚ) L F :=
    IsScalarTower.of_algebraMap_eq fun p => (cmp p).symm
  have : IsScalarTower ℚ (MvPolynomial ι ℚ) F := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    exact (MvPolynomial.aeval_C x a).symm
  have : Algebra.FormallyEtale (MvPolynomial ι ℚ) F :=
    Algebra.FormallyEtale.comp (MvPolynomial ι ℚ) L F
  let eqv := tensorKaehlerEquivOfFormallyEtale ℚ (MvPolynomial ι ℚ) F
  let b := ((mvPolynomialBasis ℚ ι).baseChange F).map eqv
  have values (i : ι) : b i = D ℚ F (x i) := by
    rw [show x i = algebraMap (MvPolynomial ι ℚ) F (MvPolynomial.X i)
      from (MvPolynomial.aeval_X x i).symm]
    simp only [b, Module.Basis.map_apply, Module.Basis.baseChange_apply,
      mvPolynomialBasis_apply,eqv]
    symm
    rw [← LinearEquiv.symm_apply_eq]
    exact tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ℚ (MvPolynomial ι ℚ) F
      (MvPolynomial.X i)
  refine ⟨(((b.constr F v).compDer (D ℚ F)).restrictScalars ℤ),fun i => ?_⟩
  change b.constr F v (D ℚ F (x i)) = v i
  rw [← values,b.constr_basis]

theorem independent_of_algebraicIndependent {x : Bool → F} (h : AlgebraicIndependent ℚ x) :
    Independent (x false) (x true) := by
  classical
  obtain ⟨S,hs,hS⟩ := exists_isTranscendenceBasis_superset h.to_subtype_range
  have hx : x true ≠ x false := h.injective.ne (by decide)
  obtain ⟨a,ha⟩ := extend_values hS (fun i => if (i:F) = x false then (1:F) else 0)
  obtain ⟨b,hb⟩ := extend_values hS (fun i => if (i:F) = x true then (1:F) else 0)
  have f : x false ∈ S := hs ⟨false,rfl⟩
  have t : x true ∈ S := hs ⟨true,rfl⟩
  refine ⟨a,b,?_,?_,?_,?_⟩
  · simpa using ha ⟨_,f⟩
  · simpa [Ne.symm hx] using hb ⟨_,f⟩
  · simpa [hx] using ha ⟨_,t⟩
  · simpa using hb ⟨_,t⟩

theorem independent_triangle (a b c d e f g : RatFunc F)
    (σ : RatFunc F →+* RatFunc F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (sa : σ a = a⁻¹) (sb : σ b = b⁻¹) (sc : σ c = c⁻¹) (sg : σ g = g⁻¹)
    (hp : a*b*c*(d*e*f) = g^3)
    (hs : a+b+c+d+e+f = g*(1/a+1/b+1/c+1/d+1/e+1/f))
    {x : Bool → F} (hi : AlgebraicIndependent ℚ x)
    (hx : Starts (x false) (g/(b*c))) (hy : Starts (1-x false) (a*c/g)) (ht0 : Starts (x true) (g/(e*f))) :
    (a*b/g)*(a*c/g)*(b*c/g) ≠ -1 :=
  triangle_obstruction _ _ _ _ _ _ _ σ ha hb hc hd he hf hg sa sb sc sg hp hs
    (independent_of_algebraicIndependent hi) hx hy ht0

end BeilinsonSoule.Height
