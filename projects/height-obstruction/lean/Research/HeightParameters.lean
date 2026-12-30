module

public import Research.HeightLog
public import Mathlib.Algebra.Polynomial.Reverse

/-! Regularity under polynomial evaluation and the change of the parameter derivation. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open WithZero Polynomial

namespace BeilinsonSoule.Height

variable {F K : Type*} [Field F] [Field K]
variable {v : Valuation F ℤᵐ⁰} {D : Frame F} {π x y t z θ : F}

structure IntegralAt (v : Valuation F ℤᵐ⁰) (D : Frame F) (x : F) : Prop where
  size : v x ≤ 1
  der : ∀ i, v (D i x) ≤ 1

theorem IntegralAt.add (p : IntegralAt v D x) (q : IntegralAt v D y) :
    IntegralAt v D (x+y) where
  size := v.map_add_le p.size q.size
  der i := by
    rw [map_add]
    exact v.map_add_le (p.der i) (q.der i)

theorem IntegralAt.mul (p : IntegralAt v D x) (q : IntegralAt v D y) :
    IntegralAt v D (x*y) where
  size := prod_bound v p.size q.size
  der i := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact v.map_add_le (prod_bound v p.size (q.der i)) (prod_bound v q.size (p.der i))

theorem IntegralAt.pow (p : IntegralAt v D x) (n : ℕ) :
    IntegralAt v D (x^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨v.map_one.le, by intro i;simp⟩
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul p

theorem IntegralAt.eval (p : IntegralAt v D x) {f : K →+* F}
    (c : ∀ a : K, IntegralAt v D (f a)) (r : K[X]) :
    IntegralAt v D (r.eval₂ f x) := by
  induction r using Polynomial.induction_on' with
  | add r s ih jh =>
    rw [eval₂_add]
    exact ih.add jh
  | monomial n a =>
    rw [eval₂_monomial]
    exact (c a).mul (p.pow n)

noncomputable def scaleFirst (r : F) (D : Frame F) : Frame F :=
  fun i => if i = 0 then r • D i else D i

theorem scaleFirst_first (r x : F) (D : Frame F) : scaleFirst r D 0 x = r * D 0 x := by
  simp [scaleFirst, smul_eq_mul]

theorem scaleFirst_other (r x : F) (D : Frame F) (i : Fin 3) (h : i ≠ 0) :
    scaleFirst r D i x = D i x := by
  simp [scaleFirst,h]

theorem scaleFirst_jac (r : F) (D : Frame F) (x y z : F) :
    jac (scaleFirst r D) x y z = r * jac D x y z := by
  unfold jac det logcol dl
  simp only [scaleFirst_first, scaleFirst_other _ _ _ 1 (by decide),
      scaleFirst_other _ _ _ 2 (by decide)]
  ring

theorem Minors.scaled (m : Minors D x y t z θ) (r : F) :
    Minors (scaleFirst r D) x y t z (r*θ) := by
  constructor
  · rw [scaleFirst_jac,m.abc]; ring
  · rw [scaleFirst_jac,m.abd]; ring
  · rw [scaleFirst_jac,m.cda]; ring
  · rw [scaleFirst_jac,m.cdb]; ring

theorem scaled_parameter (h : x ≠ 0) (h0 : D 0 x = 1)
    (hi : ∀ i, i ≠ 0 → D i x = 0)
    (hx : v x⁻¹ ≤ 1) : IntegralAt v (scaleFirst (x^2) D) x⁻¹ := by
  refine ⟨hx,?_⟩
  intro i
  by_cases e : i = 0
  · subst i
    rw [scaleFirst_first,on_inv _ _ h,h0,mul_div_cancel₀ _ (pow_ne_zero 2 h),v.map_neg,v.map_one]
  rw [scaleFirst_other _ _ _ _ e,on_inv _ _ h,hi i e]
  simp

end BeilinsonSoule.Height
