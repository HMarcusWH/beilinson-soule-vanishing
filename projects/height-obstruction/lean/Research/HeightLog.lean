module

public import Research.HeightOrders
public import Research.HeightPlaces

/-! The wedge of three logarithmic differentials has at worst a simple pole. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open WithZero

namespace BeilinsonSoule.Height

variable {F : Type*} [Field F] {v : Valuation F ℤᵐ⁰}
variable {D : Frame F} {π x y t z θ : F} {X Y Z : Col F}

theorem det_regular (hx : Bounded v X) (hy : Bounded v Y) (hz : Bounded v Z) :
    v (det X Y Z) ≤ 1 := by
  have two (i j : Fin 3) : v (Y i*Z j - Y j*Z i) ≤ 1 :=
    v.map_sub_le (prod_bound v (hy i) (hz j)) (prod_bound v (hy j) (hz i))
  exact v.map_add_le (v.map_sub_le (prod_bound v (hx 0) (two 1 2))
    (prod_bound v (hx 1) (two 0 2))) (prod_bound v (hx 2) (two 0 1))

theorem Chart.small_log (h : Chart v D π) (hs : v x < 1) :
    Bounded v (fun i => x*logcol D π i) := by
  intro i
  dsimp only
  unfold logcol dl
  rw [← mul_div_assoc, mul_div_right_comm]
  exact prod_bound v (h.small hs) (h.der i)

theorem Chart.simple (h : Chart v D π) (x y z c : F) (hc : v c < 1) :
    v (c * jac D x y z) ≤ 1 := by
  obtain ⟨X,a,hx,ha,ex⟩ := h.log_form x
  obtain ⟨Y,b,hy,hb,ey⟩ := h.log_form y
  obtain ⟨Z,d,hz,hd,ez⟩ := h.log_form z
  let L := logcol D π
  let T : Col F := fun i => c*L i
  have ht : Bounded v T := h.small_log hc
  have e : c * jac D x y z =
      c*det X Y Z + a*det T Y Z + b*det X T Z + d*det X Y T := by
    unfold jac
    rw [ex,ey,ez,expand]
    unfold T L det
    ring
  rw [e]
  exact v.map_add_le (v.map_add_le (v.map_add_le
    (prod_bound v hc.le (det_regular hx hy hz)) (prod_bound v ha (det_regular ht hy hz)))
    (prod_bound v hb (det_regular hx ht hz))) (prod_bound v hd (det_regular hx hy ht))

theorem Chart.test (h : Chart v D π) : Tests v D where
  six := h.six
  unit _ _ _ a b c := det_regular (h.unit a) (h.unit b) (h.unit c)
  simple := h.simple

theorem Chart.regular (p : Chart v D π) (h : Minors D x y t z θ)
    (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0)
    (hd : grad z t ≠ 0) : v θ ≤ 1 :=
  p.test.regular h hx hy ht hz hd

end BeilinsonSoule.Height
