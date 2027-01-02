import JetTest

/-!
One nonzero coefficient excludes every low-cost realization in arbitrary commutative rings.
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


variable {S F : Type} [CommRing S] [IsDomain S] [Field F] [IsAlgClosed F]

omit [IsDomain S] in
theorem finite_type_countable [Algebra.FiniteType ℤ S] : Countable S := by
  obtain ⟨k,_,h⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℤ) (S := S)).mp
    inferInstance
  have : Countable (Fin k →₀ ℕ) := (Finsupp.graph_injective _ _).countable
  have : Countable ((Fin k →₀ ℕ) →₀ ℤ) := (Finsupp.graph_injective _ _).countable
  have : Countable (MvPolynomial (Fin k) ℤ) :=
    (AddMonoidAlgebra.coeff_injective (R := ℤ) (M := Fin k →₀ ℕ)).countable
  exact h.countable

/-- All base changes, including nonreduced ones, kill a single common nonzero element.
The bound counts terms in the actual rational bar chain. -/
theorem exclusion [Countable S] {a : S →+* F} (ha : Function.Injective a)
    (z : Chain (SquareGL S n)) (h : ¬Filled d m (push (SquareGL.map a n) z)) :
    ∃ b : S, b ≠ 0 ∧ ∀ (R : Type) [CommRing R] (f : S →+* R),
      Filled d m (push (SquareGL.map f n) z) → f b = 0 := by
  by_contra hn
  push Not at hn
  have : Nonempty {x : S // x ≠ 0} := ⟨1,one_ne_zero⟩
  obtain ⟨g,hg⟩ := exists_surjective_nat {x : S // x ≠ 0}
  let b (i : ℕ) := ∏ j ∈ Finset.range (i+1), (g j).val
  have hb (i : ℕ) : b i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => (g j).property)
  choose R inst f hfill hne using fun i => hn (b i) (hb i)
  have he : Detects R f := by
    intro x hx
    obtain ⟨j,hj⟩ := hg ⟨x,hx⟩
    refine eventually_atTop.mpr ⟨j,fun i hi hix => hne i ?_⟩
    unfold b
    rw [map_prod]
    exact Finset.prod_eq_zero (i := j) (Finset.mem_range.mpr (by omega))
      (by rw [hj]; exact hix)
  exact h (cofinal_cost ha he z (Eventually.of_forall hfill).frequently)

#print axioms finite_type_countable
#print axioms exclusion

end WeightProof.Jets
