module

public import Research.HeightParameters
public import Mathlib.FieldTheory.RatFunc.Basic

/-! The local-order calculation for fractions, finite parameters and the reverse polynomial. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open WithZero Polynomial

namespace BeilinsonSoule.Height

variable {F K : Type*} [Field F] [Field K]
variable {v : Valuation F ℤᵐ⁰} {D : Frame F} {π x : F}

theorem order_exists {s : ℤᵐ⁰} (hp : 0 < s) (hs : s ≤ 1) :
    ∃ n : ℕ, s = exp (-(n : ℤ)) := by
  have e : exp (WithZero.log s) = s := exp_log hp.ne'
  have l : WithZero.log s ≤ 0 := exp_le_exp.mp (by rw [e,exp_zero];exact hs)
  use (-WithZero.log s).toNat
  have t : -(((-WithZero.log s).toNat : ℕ) : ℤ) = WithZero.log s := by omega
  rw [t,e]

theorem finite_order (φ : K[X] →+* F) (p : K[X])
    (hπ : v (φ p) = exp (-1 : ℤ))
    (hP : ∀ q : K[X], IntegralAt v D (φ q))
    (hdiv : ∀ q : K[X], v (φ q) < 1 → p ∣ q)
    (n : ℕ) (q : K[X]) (e : v (φ q) = exp (-(n : ℤ))) :
    LocalOrder v D (φ p) (φ q) n := by
  induction n generalizing q with
  | zero =>
    simp only [Nat.cast_zero] at e ⊢
    exact .zero (by simpa using e) (hP q).der
  | succ n ih =>
    have hq : v (φ q) < 1 := by
      rw [e,← exp_zero (M:=ℤ),exp_lt_exp]
      omega
    obtain ⟨r,rfl⟩ := hdiv q hq
    have e' : v (φ r) = exp (-(n : ℤ)) := by
      rw [map_mul,v.map_mul,hπ] at e
      apply mul_left_cancel₀ (a := exp (-1 : ℤ)) exp_pos.ne'
      rw [e,← exp_add]
      congr 1
      omega
    rw [map_mul,Nat.cast_succ,add_comm]
    exact (LocalOrder.param hπ).mul (ih _ e')

theorem at_infinity {f : K →+* F}
    (h0 : v x⁻¹ = exp (-1 : ℤ)) (hx : IntegralAt v D x⁻¹)
    (hc : ∀ c : K, IntegralAt v D (f c))
    (q : K[X]) (e : v (q.eval₂ f x) = exp (q.natDegree : ℤ)) :
    LocalOrder v D x⁻¹ (q.eval₂ f x) (-(q.natDegree : ℤ)) := by
  have he : x ≠ 0 := by
    intro h
    rw [h,inv_zero,v.map_zero] at h0
    exact exp_pos.ne' h0.symm
  let _ : Invertible x := invertibleOfNonzero he
  have rev := Polynomial.eval₂_reverse_mul_pow f x q
  rw [invOf_eq_inv] at rev
  have h : LocalOrder v D x⁻¹ x (-1) := by
    simpa only [inv_inv] using (LocalOrder.param (D := D) h0).inv
  have t : LocalOrder v D x⁻¹ (x^q.natDegree) (-(q.natDegree : ℤ)) := by
    simpa using h.pow q.natDegree
  have hxq := t.size
  rw [neg_neg] at hxq
  rw [← rev,v.map_mul,hxq] at e
  have a : v (q.reverse.eval₂ f x⁻¹) = 1 := by
    exact mul_right_cancel₀ (b := exp (q.natDegree : ℤ)) exp_pos.ne' (by rwa [one_mul])
  have b := LocalOrder.zero (π := x⁻¹) a (hx.eval hc q.reverse).der
  rw [← rev, ← zero_add (-(q.natDegree : ℤ))]
  exact b.mul t

theorem rational_chart {V : Valuation (RatFunc K) ℤᵐ⁰} {E : Frame (RatFunc K)}
    {u : RatFunc K} (h6 : V 6 = 1)
    (hπ : V u = exp (-1 : ℤ)) (hd : ∀ i, V (E i u) ≤ 1)
    (h : ∀ q : K[X], q ≠ 0 → ∃ n : ℤ,
        LocalOrder V E u (algebraMap K[X] (RatFunc K) q) n) :
    Chart V E u := by
  refine ⟨h6,hπ,hd,?_⟩
  intro r
  induction r using RatFunc.induction_on with
  | f p q hq =>
    intro h0
    have hp : p ≠ 0 := by
      intro he
      simp [he] at h0
    obtain ⟨a,ha⟩ := h p hp
    obtain ⟨b,hb⟩ := h q hq
    exact ⟨a+ -b,by rw [div_eq_mul_inv];exact ha.mul hb.inv⟩

end BeilinsonSoule.Height
