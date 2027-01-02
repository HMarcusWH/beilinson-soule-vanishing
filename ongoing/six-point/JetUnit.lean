import JetOpen
import Approximation

/-!
Choose a closed point of a principal open. A unit there remains a unit modulo every power of the maximal ideal.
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

theorem int_jacobson : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.mpr fun P hp => ?_
  by_cases h : P = ⊥
  · subst P
    refine eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr ?_
    by_contra hn
    have hu := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx x)
    have hlt : 1 < x * x + 1 := lt_add_of_pos_left 1 (mul_self_pos.mpr hn)
    omega
  · have : P.IsMaximal := IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem int_quotient_finite {P : Ideal ℤ} (h : P ≠ ⊥) : Finite (ℤ ⧸ P) := by
  obtain ⟨n, rfl⟩ := Submodule.IsPrincipal.principal P
  have : NeZero n := ⟨by simpa using h⟩
  exact inferInstanceAs (Finite (ℤ ⧸ Ideal.span {n}))

theorem finite_field (L : Type) [Field L] [Algebra.FiniteType ℤ L] : Finite L := by
  let := int_jacobson
  have : Module.Finite ℤ L := finite_of_finite_type_of_isJacobsonRing ℤ L
  let P := (⊥ : Ideal L).under ℤ
  have h : P.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap ℤ L)
    (RingHom.finite_algebraMap.mpr inferInstance).to_isIntegral ⊥
  have : Finite (ℤ ⧸ P) := int_quotient_finite
    (Ring.ne_bot_of_isMaximal_of_not_isField h Int.not_isField)
  have : Module.Finite (ℤ ⧸ P) (L ⧸ (⊥ : Ideal L)) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Finite (L ⧸ (⊥ : Ideal L)) := Module.finite_of_finite (ℤ ⧸ P)
  exact Finite.of_injective _ (Ideal.Quotient.mk (⊥ : Ideal L)).injective


variable {S : Type} [CommRing S] [IsDomain S]

theorem misses [IsJacobsonRing S] {b : S} (hb : b ≠ 0) :
    ∃ I : Ideal S, I.IsMaximal ∧ b ∉ I := by
  by_contra! h
  have he : b ∈ Ideal.jacobson (⊥ : Ideal S) := by
    refine Ideal.mem_sInf.mpr fun I hi => h I ?_
    exact hi.2
  rw [isJacobsonRing_iff_prime_eq.mp inferInstance _ Ideal.isPrime_bot] at he
  exact hb (Ideal.mem_bot.mp he)

abbrev test (I : Ideal S) (k : ℕ) := Ideal.Quotient.mk (I ^ k)

omit [IsDomain S] in
theorem test_unit {b : S} {I : Ideal S} (hI : I.IsMaximal) (hb : b ∉ I) (k : ℕ) :
    IsUnit (test I k b) := by
  let _ := Ideal.Quotient.field I
  let a := Ideal.Quotient.mk I
  have hn : a b ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hb
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective ((a b)⁻¹)
  have he : 1 - b*x ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_one,map_mul,hx]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ hn).symm
  have hp : IsNilpotent (1-test I k b*test I k x) := by
    refine ⟨k,?_⟩
    rw [← map_mul,← map_one (test I k),← map_sub,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow he k)
  have hu := hp.isUnit_one_sub
  rw [sub_sub_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem closed_point [Algebra.FiniteType ℤ S] {b : S} (hb : b ≠ 0) :
    ∃ I : Ideal S, I.IsMaximal ∧ Finite (S ⧸ I) ∧ ∀ k, IsUnit (test I k b) := by
  let _ := int_jacobson
  let _ : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := ℤ)
  obtain ⟨I,hI,hi⟩ := misses hb
  let _ := Ideal.Quotient.field I
  exact ⟨I,hI,@finite_field (S ⧸ I) _ (Algebra.FiniteType.quotient ℤ I),test_unit hI hi⟩

#print axioms int_jacobson
#print axioms int_quotient_finite
#print axioms finite_field
#print axioms misses
#print axioms test_unit
#print axioms closed_point

end WeightProof.Jets
