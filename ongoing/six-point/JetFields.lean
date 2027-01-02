import JetProduct
import Mathlib.RingTheory.Localization.FractionRing

/-!
Transport a filling between fields containing the same coefficient domain. No choice of a common transcendence basis is needed.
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

variable {S F E : Type} [CommRing S] [IsDomain S] [Field F] [Field E]

omit [IsDomain S] in
theorem agrees (L : Type) [Field L] [Algebra S L] [IsFractionRing S L]
    (M : Type) [Field M] [Algebra L M] [Algebra.IsAlgebraic L M]
    [IsAlgClosed E] (e : S →+* E) (he : Function.Injective e) :
    ∃ b : M →+* E, b.comp ((algebraMap L M).comp (algebraMap S L)) = e := by
  let j : L →+* E := IsFractionRing.lift he
  let _ := j.toAlgebra
  let b : M →ₐ[L] E := IsAlgClosed.lift
  refine ⟨b.toRingHom, RingHom.ext fun x => ?_⟩
  exact (b.commutes (algebraMap S L x)).trans (IsFractionRing.lift_algebraMap he x)

theorem field_cost [IsAlgClosed F] {f : S →+* F} {e : S →+* E}
    (hf : Function.Injective f) (he : Function.Injective e)
    (z : Chain (SquareGL S n)) (h : Filled d m (push (SquareGL.map e n) z)) :
    Filled d m (push (SquareGL.map f n) z) := by
  let L := FractionRing S
  let M := AlgebraicClosure L
  let a := (algebraMap L M).comp (algebraMap S L)
  let c := algebraMap E (AlgebraicClosure E)
  obtain ⟨b,hb⟩ := agrees L M (c.comp e) (c.injective.comp he)
  obtain ⟨r,hr⟩ := agrees L M f hf
  have ha : Filled d m (push (SquareGL.map a n) z) := by
    apply (Specialize.invariant b _).mp
    rw [push_comp]
    change Filled _ _ (push (SquareGL.map (b.comp
      ((algebraMap L M).comp (algebraMap S L))) n) z)
    rw [hb,← push_comp]
    exact reduce_cost _ h
  have ht := reduce_cost (SquareGL.map r n) ha
  rw [push_comp] at ht
  change r.comp a = f at hr
  rwa [hr] at ht

#print axioms agrees
#print axioms field_cost

end WeightProof.Jets
