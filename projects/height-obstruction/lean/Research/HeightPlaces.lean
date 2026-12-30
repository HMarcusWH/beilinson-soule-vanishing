module

public import Research.HeightBounds
public import Research.HeightMinors

/-! No pole of the absolute three-form, including at the bad fibers. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace BeilinsonSoule.Height

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation F Γ)

structure Tests (D : Frame F) : Prop where
  six : v (6 : F) = 1
  unit : ∀ (x y z : F), v x = 1 → v y = 1 → v z = 1 → v (jac D x y z) ≤ 1
  simple : ∀ (x y z c : F), v c < 1 → v (c * jac D x y z) ≤ 1

theorem small_factor {x y : F} {s : Γ}
    (h6 : v (6 : F) = 1) (hs : s < 1)
    (hx : v x = 1) (hy : v y = 1)
    (ha : v (grad x y) ≤ s) (hb : v (grad y x) ≤ s) :
    gp x ≠ 0 ∧ v (g x / (x*gp x)) ≤ s := by
  have g0 := root_bound v hx hy ha hb
  have g1 := gp_lower v hx (g0.trans_lt hs) h6
  have gp0 : 0 < v (gp x) := zero_lt_one.trans_le g1
  refine ⟨v.pos_iff.mp gp0,?_⟩
  rw [v.map_div,v.map_mul,hx,one_mul,div_le_iff₀ gp0]
  exact g0.trans (le_mul_of_one_le_right zero_le g1)

variable {v} {D : Frame F} {x y t z θ : F}

theorem Tests.last (p : Tests v D) (h : Minors D x y t z θ)
    (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0)
    (ha : v (grad x y) ≤ v (grad z t))
    (hb : v (grad y x) ≤ v (grad z t))
    (hc : v (grad t z) ≤ v (grad z t))
    (hd : 0 < v (grad z t)) : v θ ≤ 1 := by
  have h0 := v.pos_iff.mp hd
  have e : θ = (grad z t)⁻¹ * jac D x y t := by
    rw [h.abc, inv_mul_cancel_left₀ h0]
  by_cases he : 1 < v (grad z t)
  · rw [e]
    apply p.simple
    rw [v.map_inv]
    exact inv_lt_one_of_one_lt₀ he
  have hj := le_of_not_gt he
  have a := on_torus v hx hy (ha.trans hj) (hb.trans hj)
  have b := on_torus v hy hx (hb.trans hj) (ha.trans hj)
  have c := on_torus v ht hz (hc.trans hj) hj
  have d := on_torus v hz ht hj (hc.trans hj)
  rcases hj.eq_or_lt with q|q
  · have u := p.unit x y t a b c
    rwa [h.abc,v.map_mul,q,one_mul] at u
  obtain ⟨xa,ea⟩ := small_factor v p.six q a b ha hb
  obtain ⟨ya,eb⟩ := small_factor v p.six q b a hb ha
  obtain ⟨ta,ec⟩ := small_factor v p.six q c d hc le_rfl
  rw [e, factor_jac _ _ _ _ hx hy ht xa ya ta,← mul_assoc]
  apply p.simple
  rw [v.map_mul,v.map_inv,v.map_mul,v.map_mul,← mul_assoc,← mul_assoc]
  have h1 := (inv_mul_le_iff₀ hd).mpr (show v (g x / (x*gp x)) ≤ v (grad z t)*1 by rwa [mul_one])
  have h2 := (mul_le_of_le_one_left zero_le h1).trans eb
  exact ((mul_le_of_le_one_left zero_le (h2.trans hj)).trans ec).trans_lt q

theorem Tests.regular (p : Tests v D) (h : Minors D x y t z θ)
    (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0)
    (hd : grad z t ≠ 0) : v θ ≤ 1 := by
  have h0 := v.pos_iff.mpr hd
  rcases le_total (max (v (grad x y)) (v (grad y x)))
      (max (v (grad t z)) (v (grad z t))) with u | u
  · rcases le_total (v (grad t z)) (v (grad z t)) with r | r
    · rw [max_eq_right r] at u
      exact p.last h hx hy ht hz (le_max_left _ _ |>.trans u) (le_max_right _ _ |>.trans u) r h0
    · rw [max_eq_left r] at u
      rw [← v.map_neg]
      exact p.last h.right hx hy hz ht (le_max_left _ _ |>.trans u)
        (le_max_right _ _ |>.trans u) r (h0.trans_le r)
  · have a := (le_max_left _ _).trans u
    have b := (le_max_right _ _).trans u
    rcases le_total (v (grad x y)) (v (grad y x)) with r | r
    · rw [max_eq_right r] at a b
      rw [← v.map_neg]
      exact p.last h.exchange ht hz hx hy a b r (h0.trans_le b)
    · rw [max_eq_left r] at a b
      have hh := p.last h.exchange.right ht hz hy hx a b r (h0.trans_le b)
      rwa [neg_neg] at hh

end BeilinsonSoule.Height
