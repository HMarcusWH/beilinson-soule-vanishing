module

public import Research.HeightEndpoint

/-! The local obstruction at one of the endpoints. Only one pair needs inversion. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1300000

open WithZero

namespace BeilinsonSoule.Height

variable {F : Type*} [Field F] {v : Valuation F ℤᵐ⁰}
variable {D : Frame F} {π x y t z θ : F}

theorem critical_constant (d : Derivation ℤ F F) (e : g x = 0) (h6 : (6:F) ≠ 0) :
    d x = 0 := by
  have b := bezout x
  have c := on_g d x
  rw [e,mul_zero,zero_add] at b
  rw [e,map_zero] at c
  apply (mul_eq_zero.mp c.symm).resolve_left
  intro q
  exact h6 (by rw [← b,q,mul_zero])

theorem invert_zero (σ : F →+* F) (hx : x ≠ 0) (hy : y ≠ 0)
    (hσx : σ x = x⁻¹) (hσy : σ y = y⁻¹) (e : ht x y = 0) : g x = 0 := by
  have q : x⁻¹ + y⁻¹ - 1 = 0 := by
    by_contra h
    exact cannot_invert σ x y hσx hσy h e
  have p := congrArg σ q
  rw [map_sub,map_add,map_inv₀,map_inv₀,hσx,hσy,inv_inv,inv_inv,map_one,map_zero] at p
  field_simp at q
  have a : x^2-x+1 = 0 := by
    linear_combination q + (x-1)*p
  unfold g
  linear_combination (x-1)*(x+1)*a

theorem Chart.tangent_ne (p : Chart v D π) {u : F} (i : Fin 3)
    (hi : D i π = 0) (h : v (x-u) < 1) (hu : D i u = 1) : D i x ≠ 0 := by
  intro e
  have r := p.tangent_small i hi h
  rw [map_sub,e,hu,zero_sub,v.map_neg,v.map_one] at r
  exact lt_irrefl _ r

theorem unit_close {u : F} (h : v (x-u) < 1) (hu : v u = 1) : v x = 1 := by
  have e := v.map_add_eq_of_lt_right (show v (x-u) < v u by rwa [hu])
  rwa [sub_add_cancel,hu] at e

theorem small_height {u : F} (hx : v x = 1) (hy : v y = 1)
    (ha : v (x-u) < 1) (hb : v (y-(1-u)) < 1) : v (ht x y) < 1 := by
  have h : v (x+y-1) < 1 := by
    rw [show x+y-1 = (x-u)+(y-(1-u)) by ring]
    exact v.map_add_lt ha hb
  have e : v (1/x+1/y-1) ≤ 1 :=
    v.map_sub_le (v.map_add_le (by rw [one_div,v.map_inv,hx,inv_one])
        (by rw [one_div,v.map_inv,hy,inv_one])) v.map_one.le
  unfold ht
  rw [v.map_mul]
  exact (mul_le_of_le_one_right zero_le e).trans_lt h

theorem Chart.forbid (p : Chart v D π) {u w : F} (σ : F →+* F)
    (hord : ∀ n : ℤ, 0 < n → v (n : F) = 1)
    (hu : v u = 1) (hc : v (1-u) = 1) (hw : v w = 1)
    (ha : v (x-u) < 1) (hb : v (y-(1-u)) < 1) (ht0 : v (t-w) < 1)
    (d0 : D 0 π = 1) (d1 : D 1 π = 0) (d2 : D 2 π = 0)
    (a1 : D 1 u = 1) (a2 : D 2 u = 0)
    (b1 : D 1 w = 0) (b2 : D 2 w = 1)
    (hσx : σ x = x⁻¹) (hσy : σ y = y⁻¹)
    (hj : jac D x y t = 0) : False := by
  have xx := unit_close ha hu
  have yy := unit_close hb hc
  have x0 := v.pos_iff.mp (show 0 < v x by rw [xx];exact zero_lt_one)
  have y0 := v.pos_iff.mp (show 0 < v y by rw [yy];exact zero_lt_one)
  have h6 := v.pos_iff.mp (show 0 < v (6:F) by rw [p.six];exact zero_lt_one)
  have hi := small_height xx yy ha hb
  have h := p.force hord xx y0 (unit_close ht0 hw) hi
    (p.cross hu hw ha ht0 d0 d1 d2 a1 a2 b1 b2) hj
  exact p.tangent_ne 1 d1 ha a1
    (critical_constant _ (invert_zero σ x0 y0 hσx hσy h) h6)

end BeilinsonSoule.Height
