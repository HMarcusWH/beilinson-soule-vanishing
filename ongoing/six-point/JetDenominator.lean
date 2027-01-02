import JetCofinal
import Mathlib.RingTheory.Localization.FractionRing

/-!
One denominator suffices for the entries of all the filling matrices and their inverses.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.AbelianGrowth WeightProof.PatternTransfer
open Filter SixPoint.Elimination
open scoped Classical

namespace WeightProof.Jets

local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {d n m : ℕ}


variable {S : Type} [CommRing S] [IsDomain S]

variable {L : Type} [Field L] [Algebra S L] [IsFractionRing S L]

theorem chart_at (T : Finset L) (b : S) (hn : b ≠ 0)
    (hb : ∀ t ∈ T, IsLocalization.IsInteger S (b • t))
    (A : Type) [CommRing A] [Algebra S A] [IsLocalization.Away b A] :
    ∃ (B : Subring L) (a : S →+* B),
      B.subtype.comp a = algebraMap S L ∧ (∀ t ∈ T, t ∈ B) ∧
      ∀ (R : Type) [CommRing R] (f : S →+* R), IsUnit (f b) →
        ∃ g : B →+* R, g.comp a = f := by
  let j := algebraMap S L
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hu : ∀ t : Submonoid.powers b, IsUnit (j t) := by
    rintro ⟨x,i,rfl⟩
    exact isUnit_iff_ne_zero.mpr (fun hh => pow_ne_zero i hn (hj (hh.trans (map_zero _).symm)))
  let l : A →+* L := IsLocalization.lift hu
  have hl : Function.Injective l := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    intro x y
    exact ⟨fun h => by rw [← IsLocalization.lift_eq (S := A) hu x,h,
      IsLocalization.lift_eq],fun h => congrArg _ (hj h)⟩
  let B := l.range
  let a := l.rangeRestrict.comp (algebraMap S A)
  refine ⟨B,a,RingHom.ext (fun x => IsLocalization.lift_eq (S := A) hu x),?_,?_⟩
  · intro t ht
    obtain ⟨x,hx⟩ := hb t ht
    rw [Algebra.smul_def] at hx
    have hu' : IsUnit (algebraMap S A b) := IsLocalization.Away.algebraMap_isUnit b
    obtain ⟨u,eu⟩ := hu'
    refine ⟨↑u⁻¹ * (algebraMap S A x),?_⟩
    apply mul_left_cancel₀ (show j b ≠ 0 from fun e => hn (hj (e.trans (map_zero _).symm)))
    have he (y : S) : l (algebraMap S A y) = j y := IsLocalization.lift_eq (S := A) hu y
    change j b * l _ = j b * t
    rw [← show j x = j b * t from hx,← he b,← map_mul,← eu,← mul_assoc,Units.mul_inv,one_mul,he]
  · intro R _ f fb
    let c : A ≃+* B := RingEquiv.ofBijective l.rangeRestrict
      ⟨fun x y h => hl (congrArg Subtype.val h),l.rangeRestrict_surjective⟩
    refine ⟨(IsLocalization.Away.lift (S := A) b fb).comp c.symm.toRingHom,
      RingHom.ext fun x => ?_⟩
    change IsLocalization.Away.lift b fb (c.symm (c (algebraMap S A x))) = f x
    rw [c.symm_apply_apply,IsLocalization.Away.lift_eq]

#print axioms chart_at

end WeightProof.Jets
