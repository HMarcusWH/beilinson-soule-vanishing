module

public import Research.HeightJacobian

/-! Regularity of a logarithmic Jacobian at a finite or infinite place. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Height

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation F Γ)

theorem big_grad {x y : F} (hx : 1 < v x) (hy0 : y ≠ 0)
    (hy : v y ≤ v x) (ha : v (grad x y) ≤ 1) (hb : v (grad y x) ≤ 1) : False := by
  have x0 : 0 < v x := zero_lt_one.trans hx
  have y0 : 0 < v y := v.pos_iff.mpr hy0
  have hsq : v y < v (x^2) := by
    rw [v.map_pow, pow_two]
    exact hy.trans_lt (lt_mul_of_one_lt_right x0 hx)
  by_cases e : v y = 1
  · have hs : v (y^2) < v x := by rw [v.map_pow, e, one_pow]; exact hx
    have hu : v (1-x) = v x := v.map_sub_eq_of_lt_right (by rw [v.map_one];exact hx)
    unfold grad at hb
    rw [v.map_div,v.map_mul,v.map_mul,hu,v.map_add_eq_of_lt_right hs,e,one_mul,
      mul_div_cancel_right₀ _ (ne_of_gt x0)] at hb
    exact hx.not_ge hb
  · unfold grad at ha
    rw [v.map_div,v.map_mul,v.map_mul,v.map_add_eq_of_lt_left hsq, v.map_pow, pow_two,
        div_le_iff₀ (mul_pos x0 y0), one_mul] at ha
    rcases lt_or_gt_of_ne e with lt|gt
    · rw [v.map_one_sub_of_lt lt, one_mul] at ha
      exact (mul_lt_mul_of_pos_left (lt.trans hx) x0).not_ge ha
    · rw [v.map_sub_eq_of_lt_right (by rw [v.map_one];exact gt), ← mul_assoc, mul_comm (v y)] at ha
      exact (lt_mul_of_one_lt_right (mul_pos x0 y0) hx).not_ge ha

theorem upper {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : v (grad x y) ≤ 1) (hb : v (grad y x) ≤ 1) : v x ≤ 1 := by
  apply le_of_not_gt
  intro h
  rcases le_total (v x) (v y) with l | l
  · exact big_grad v (h.trans_le l) hx l hb ha
  · exact big_grad v h hy l ha hb

theorem on_torus {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : v (grad x y) ≤ 1) (hb : v (grad y x) ≤ 1) : v x = 1 := by
  have e := upper v (inv_ne_zero hx) (inv_ne_zero hy)
    (by rwa [grad_inv _ _ hx hy,v.map_neg]) (by rwa [grad_inv _ _ hy hx,v.map_neg])
  rw [v.map_inv, inv_le_one₀ (v.pos_iff.mpr hx)] at e
  exact le_antisymm (upper v hx hy ha hb) e

theorem prod_bound {x y : F} {s : Γ} (hx : v x ≤ 1) (hy : v y ≤ s) :
    v (x*y) ≤ s := by
  rw [v.map_mul]
  calc
    _ ≤ 1 * v y := mul_le_mul_of_nonneg_right hx zero_le
    _ ≤ _ := by rwa [one_mul]

theorem coeff {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) :
    v (A x y) ≤ 1 ∧ v (B x y) ≤ 1 := by
  have h2 : v (2 : F) ≤ 1 := by
    rw [← one_add_one_eq_two]
    exact v.map_add_le v.map_one.le v.map_one.le
  have hsq := prod_bound v hx hx
  rw [← pow_two] at hsq
  unfold A B
  rw [show -x^3 = -(x^2*x) by ring]
  constructor
  · exact v.map_add_le (v.map_sub_le (v.map_sub_le
      (v.map_add_le (prod_bound v hsq hy) hsq)
      (prod_bound v (prod_bound v h2 hx) hy)) hx) hy
  · exact v.map_sub_le (v.map_add_le (v.map_sub_le (v.map_add_le
      (by rw [v.map_neg]; exact prod_bound v hsq hx) hsq) (prod_bound v hx hy)) hy)
      v.map_one.le

theorem root_bound {x y : F} {s : Γ} (hx : v x = 1) (hy : v y = 1)
    (ha : v (grad x y) ≤ s) (hb : v (grad y x) ≤ s) : v (g x) ≤ s := by
  have xx := v.pos_iff.mp (show 0 < v x by rw [hx];exact zero_lt_one)
  have yy := v.pos_iff.mp (show 0 < v y by rw [hy];exact zero_lt_one)
  obtain ⟨a,b⟩ := coeff v hx.le hy.le
  rw [eliminate _ _ xx yy]
  exact prod_bound v hy.le (v.map_add_le (prod_bound v a ha) (prod_bound v b hb))

theorem gp_lower {x : F} (hx : v x = 1) (hg : v (g x) < 1)
    (h6 : v (6 : F) = 1) : 1 ≤ v (gp x) := by
  apply le_of_not_gt
  intro h
  have two : v (2 : F) ≤ 1 := by
    rw [← one_add_one_eq_two]
    exact v.map_add_le v.map_one.le v.map_one.le
  have four : v (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2+2 by ring]
    exact v.map_add_le two two
  have five : v (5 : F) ≤ 1 := by
    rw [show (5 : F) = 4+1 by ring]
    exact v.map_add_le four v.map_one.le
  have sq : v (x^2) ≤ 1 := by rw [v.map_pow,hx,one_pow]
  have cb : v (x^3) ≤ 1 := by rw [v.map_pow,hx,one_pow]
  have hL : v ((-4*x^2-5*x-6)*g x) < 1 :=
    (prod_bound v (v.map_sub_le (v.map_sub_le (prod_bound v
      (by rw [v.map_neg];exact four) sq) (prod_bound v five hx.le)) h6.le) le_rfl).trans_lt hg
  have hR : v ((x^3+x^2+x)*gp x) < 1 :=
    (prod_bound v (v.map_add_le (v.map_add_le cb sq) hx.le) le_rfl).trans_lt h
  have e := v.map_add_lt hL hR
  rw [bezout,h6] at e
  exact lt_irrefl _ e

end BeilinsonSoule.Height
