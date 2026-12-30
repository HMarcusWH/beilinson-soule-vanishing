module

public import Research.HeightFractions
public import Mathlib.FieldTheory.RatFunc.Valuation

/-!
The projective line has no regular one-forms. Here this is checked directly by
testing a rational coefficient at all irreducible polynomials and at infinity.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1300000

open WithZero Polynomial IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace BeilinsonSoule.Height

noncomputable section

variable {K : Type*} [Field K]

structure Adapted (D : Frame (RatFunc K)) : Prop where
  dx : D 0 RatFunc.X = 1
  const : ∀ a : K, D 0 (RatFunc.C a) = 0
  tangentX : ∀ i, i ≠ 0 → D i RatFunc.X = 0
  preserve : ∀ i (a : K), ∃ b : K, D i (RatFunc.C a) = RatFunc.C b

abbrev atPrime (P : HeightOneSpectrum K[X]) : Valuation (RatFunc K) ℤᵐ⁰ :=
  P.valuation (RatFunc K)

theorem prime_constant (P : HeightOneSpectrum K[X]) {a : K} (ha : a ≠ 0) :
    atPrime P (RatFunc.C a) = 1 := by
  have b (c : K) : atPrime P (RatFunc.C c) ≤ 1 :=
    P.valuation_le_one (K := RatFunc K) (Polynomial.C c)
  have e := b a⁻¹
  rw [map_inv₀,(atPrime P).map_inv,inv_le_one₀] at e
  · exact le_antisymm (b a) e
  · exact (atPrime P).pos_iff.mpr ((map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr ha)

theorem eval_poly (q : K[X]) :
    eval₂ RatFunc.C (RatFunc.X : RatFunc K) q = algebraMap K[X] (RatFunc K) q := by
  rw [← RatFunc.algebraMap_eq_C,← aeval_def,RatFunc.aeval_X_left_eq_algebraMap]

variable {D : Frame (RatFunc K)}

theorem Adapted.poly (a : Adapted D) (P : HeightOneSpectrum K[X]) (q : K[X]) :
    IntegralAt (atPrime P) D (algebraMap K[X] (RatFunc K) q) := by
  have d : IntegralAt (atPrime P) D RatFunc.X := by
    refine ⟨P.valuation_le_one (K := RatFunc K) Polynomial.X,?_⟩
    intro i
    by_cases h : i = 0
    · subst i;rw [a.dx,map_one]
    rw [a.tangentX i h]
    simp
  rw [← eval_poly]
  apply d.eval
  intro c
  refine ⟨P.valuation_le_one (K := RatFunc K) (Polynomial.C c),?_⟩
  intro i
  obtain ⟨b,hb⟩ := a.preserve i c
  rw [hb]
  exact P.valuation_le_one (K := RatFunc K) (Polynomial.C b)

variable [CharZero K]

theorem Adapted.prime (a : Adapted D) (P : HeightOneSpectrum K[X]) (p : K[X])
    (hp : p ≠ 0) (e : P.asIdeal = Ideal.span {p}) :
    Chart (atPrime P) D (algebraMap K[X] (RatFunc K) p) := by
  have hπ : atPrime P (algebraMap K[X] (RatFunc K) p) = exp (-1 : ℤ) := by
    unfold atPrime
    rw [valuation_of_algebraMap,intValuation_singleton _ hp e]
  have h6 := prime_constant P (show (6:K) ≠ 0 by exact OfNat.ofNat_ne_zero _)
  rw [map_ofNat] at h6
  apply rational_chart h6 hπ (a.poly P p).der
  intro q hq
  obtain ⟨n,hn⟩ := order_exists ((atPrime P).pos_iff.mpr (RatFunc.algebraMap_ne_zero hq))
    (a.poly P q).size
  refine ⟨n,finite_order (algebraMap K[X] (RatFunc K)) p hπ (a.poly P) ?_ n q hn⟩
  intro r hr
  have hh := (P.valuation_lt_one_iff_mem (K := RatFunc K) r).mp hr
  rwa [e,Ideal.mem_span_singleton] at hh

theorem Adapted.all_primes (a : Adapted D) (P : HeightOneSpectrum K[X]) :
    ∃ π, Chart (atPrime P) D π := by
  let p := Submodule.IsPrincipal.generator P.asIdeal
  have e : P.asIdeal = Ideal.span {p} := (Submodule.IsPrincipal.span_singleton_generator _).symm
  have h : p ≠ 0 := by
    intro he
    exact P.ne_bot (e.trans (Ideal.span_singleton_eq_bot.mpr he))
  exact ⟨_,a.prime P p h e⟩

theorem Adapted.infinity (a : Adapted D) [DecidableEq (RatFunc K)] :
    Chart (RatFunc.inftyValuation K) (scaleFirst (RatFunc.X^2) D) RatFunc.X⁻¹ := by
  let V := RatFunc.inftyValuation K
  let U := scaleFirst (RatFunc.X^2) D
  have hπ : V (RatFunc.X : RatFunc K)⁻¹ = exp (-1 : ℤ) := by
    simpa only [one_div] using RatFunc.inftyValuation.X_inv K
  have hdx : IntegralAt V U RatFunc.X⁻¹ := by
    apply scaled_parameter RatFunc.X_ne_zero a.dx a.tangentX
    rw [hπ,← exp_zero (M:=ℤ),exp_le_exp]
    decide
  have c (z : K) : V (RatFunc.C z) ≤ 1 := by
    by_cases h : z = 0
    · simp [h]
    exact (RatFunc.inftyValuation.C K h).le
  have hc : ∀ z : K, IntegralAt V U (RatFunc.C z) := by
    intro z
    refine ⟨c z,?_⟩
    intro i
    by_cases h : i = 0
    · subst i
      unfold U
      rw [scaleFirst_first, a.const, mul_zero]
      simp
    obtain ⟨w,hw⟩ := a.preserve i z
    unfold U
    rw [scaleFirst_other _ _ _ _ h,hw]
    exact c w
  have h6 := RatFunc.inftyValuation.C K (show (6:K) ≠ 0 by exact OfNat.ofNat_ne_zero _)
  rw [map_ofNat] at h6
  apply rational_chart h6 hπ hdx.der
  intro q hq
  refine ⟨-(q.natDegree : ℤ),?_⟩
  rw [← eval_poly]
  apply at_infinity hπ hdx hc
  rw [eval_poly]
  exact RatFunc.inftyValuation.polynomial K hq

omit [CharZero K] in
theorem vanish_on_line (θ : RatFunc K) [DecidableEq (RatFunc K)]
    (hp : ∀ P : HeightOneSpectrum K[X], atPrime P θ ≤ 1)
    (hi : RatFunc.inftyValuation K (RatFunc.X^2*θ) ≤ 1) : θ = 0 := by
  obtain ⟨q,rfl⟩ := mem_integers_of_valuation_le_one (R := K[X]) (K := RatFunc K) θ hp
  by_cases e : q = 0
  · simp [e]
  have hq : RatFunc.inftyValuation K (algebraMap K[X] (RatFunc K) q) =
      exp (q.natDegree : ℤ) := RatFunc.inftyValuation.polynomial K e
  rw [map_mul,map_pow,hq,RatFunc.inftyValuation.X,pow_two,← exp_add,← exp_add,
      ← exp_zero (M:=ℤ),exp_le_exp] at hi
  omega

theorem Adapted.global_zero (a : Adapted D) {x y t z θ : RatFunc K}
    (m : Minors D x y t z θ)
    (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0)
    (hd : grad z t ≠ 0) : θ = 0 := by
  classical
  apply vanish_on_line
  · intro P
    obtain ⟨_,p⟩ := a.all_primes P
    exact p.regular m hx hy ht hz hd
  exact a.infinity.regular (m.scaled (RatFunc.X^2)) hx hy ht hz hd

end
end BeilinsonSoule.Height
