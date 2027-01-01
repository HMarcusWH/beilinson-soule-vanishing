import Residue
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Data.ZMod.QuotientRing

/-!
Approximating a countable field by a sequence of finite fields.
Take any maximal ideal in each finitely generated integer subalgebra
of an exhaustion. Compatibility of the maximal ideals is unnecessary.
Each individual ring identity holds on a tail, so it survives in the
ultraproduct.
-/

set_option autoImplicit false

open Filter

namespace WeightProof.Approximation

private theorem int_jacobson : IsJacobsonRing ℤ := by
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

private theorem int_quotient_finite {P : Ideal ℤ} (h : P ≠ ⊥) : Finite (ℤ ⧸ P) := by
  obtain ⟨n, rfl⟩ := Submodule.IsPrincipal.principal P
  have : NeZero n := ⟨by simpa using h⟩
  exact inferInstanceAs (Finite (ℤ ⧸ Ideal.span {n}))

private theorem finite_field (L : Type) [Field L] [Algebra.FiniteType ℤ L] : Finite L := by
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

/-- Every countable field embeds into an ultraproduct of finite fields.
A ring homomorphism from a field into a field is injective. -/
theorem embeds (k : Type) [Field k] [Countable k] :
    ∃ (F : ℕ → Type) (_ : ∀ i, Field (F i)) (_ : ∀ i, Finite (F i)),
      Nonempty (k →+* Residue.K F (hyperfilter ℕ)) := by
  classical
  obtain ⟨a, ha⟩ := exists_surjective_nat k
  let R (i : ℕ) := Algebra.adjoin ℤ (a '' Set.Iio i)
  have : ∀ i, Algebra.FiniteType ℤ (R i) :=
    fun i => Algebra.FiniteType.adjoin_of_finite ((Set.finite_Iio i).image a)
  have mem (x : k) : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), x ∈ R i := by
    obtain ⟨n, rfl⟩ := ha x
    exact ((eventually_gt_atTop n).filter_mono Nat.hyperfilter_le_atTop).mono
      fun _ hi => Algebra.subset_adjoin (Set.mem_image_of_mem a hi)
  choose m hm using fun i => Ideal.exists_maximal (R i)
  let F (i : ℕ) := (R i) ⧸ (m i)
  let : ∀ i, Field (F i) := fun i => Ideal.Quotient.field (m i)
  have hft (i : ℕ) : Algebra.FiniteType ℤ (F i) := Algebra.FiniteType.quotient ℤ (m i)
  let f (i : ℕ) : R i →+* F i := Ideal.Quotient.mk (m i)
  let g (x : k) (i : ℕ) : F i := if h : x ∈ R i then f i ⟨x,h⟩ else 0
  have good (x : k) (i : ℕ) (h : x ∈ R i) : g x i = f i ⟨x,h⟩ := by
    simp only [g, dite_eq_left h]
  refine ⟨F, inferInstance, fun i => @finite_field (F i) _ (hft i), ⟨{
    toFun := fun x => Residue.φ F (hyperfilter ℕ) (g x)
    map_one' := ?_
    map_mul' := ?_
    map_zero' := ?_
    map_add' := ?_ }⟩⟩
  · have h : g 1 = 1 := funext fun i =>
      (good 1 i (R i).one_mem).trans (map_one (f i))
    rw [h, map_one]
  · intro x y
    rw [← map_mul, Residue.eq_iff]
    refine ((mem x).and (mem y)).mono fun i hi => ?_
    rw [Pi.mul_apply, good x i hi.1, good y i hi.2, good _ i ((R i).mul_mem hi.1 hi.2)]
    exact map_mul (f i) ⟨x,hi.1⟩ ⟨y,hi.2⟩
  · have h : g 0 = 0 := funext fun i =>
      (good 0 i (R i).zero_mem).trans (map_zero (f i))
    rw [h, map_zero]
  · intro x y
    rw [← map_add, Residue.eq_iff]
    refine ((mem x).and (mem y)).mono fun i hi => ?_
    rw [Pi.add_apply, good x i hi.1, good y i hi.2, good _ i ((R i).add_mem hi.1 hi.2)]
    exact map_add (f i) ⟨x,hi.1⟩ ⟨y,hi.2⟩

#print axioms embeds

end WeightProof.Approximation
