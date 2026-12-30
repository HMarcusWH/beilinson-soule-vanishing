module

public import Research.HeightIndependence
public import Research.HeightTriangles

/-! No degree restriction on the functions, and only one product is marked. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.Height

variable {K : Type*} [Field K] [CharZero K]

theorem triangle_obstruction (a b c d e f g : RatFunc K)
    (σ : RatFunc K →+* RatFunc K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (sa : σ a = a⁻¹) (sb : σ b = b⁻¹) (sc : σ c = c⁻¹) (sg : σ g = g⁻¹)
    (hp : a*b*c*(d*e*f) = g^3)
    (hs : a+b+c+d+e+f = g*(1/a+1/b+1/c+1/d+1/e+1/f))
    {u w : K} (hi : Independent u w)
    (hx : Starts u (g/(b*c))) (hy : Starts (1-u) (a*c/g)) (ht0 : Starts w (g/(e*f))) :
    (a*b/g)*(a*c/g)*(b*c/g) ≠ -1 := by
  intro hm
  have eq := equal_height _ _ _ _ _ _ _ ha hb hc hd he hf hg hp hs hm
  have sx : σ (g/(b*c)) = (g/(b*c))⁻¹ := by
    rw [map_div₀,map_mul,sg,sb,sc,← mul_inv]
    simp only [div_eq_mul_inv,inv_inv,mul_inv]
  have sy : σ (a*c/g) = (a*c/g)⁻¹ := by
    rw [map_div₀,map_mul,sg,sa,sc,← mul_inv]
    simp only [div_eq_mul_inv,inv_inv,mul_inv]
  exact no_equal_height hi σ hx hy ht0 (div_ne_zero (mul_ne_zero hd hf) hg) sx sy eq

end BeilinsonSoule.Height
