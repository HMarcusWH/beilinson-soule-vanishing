module

public import Research.HeightLog

/-! A positive order in the common height detects two independent residual variables. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 900000

open WithZero

namespace BeilinsonSoule.Height

variable {F : Type*} [Field F] {v : Valuation F ℤᵐ⁰}
variable {D : Frame F} {π x y t z θ : F}

theorem log_minor (D : Frame F) (x y t : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    jac D x (ht x y) t = (grad y x / ht x y) * jac D x y t := by
  unfold jac det logcol
  simp only [dl, on_ht _ _ _ hx hy]
  simp only [div_eq_mul_inv]
  ring

theorem Chart.param_small (p : Chart v D π) : v π < 1 := by
  rw [p.param,← exp_zero (M:=ℤ),exp_lt_exp]
  decide

theorem Chart.param_ne (p : Chart v D π) : π ≠ 0 := by
  exact v.pos_iff.mp (by rw [p.param]; exact exp_pos)

theorem Chart.tangent_small (p : Chart v D π) (i : Fin 3)
    (hi : D i π = 0) (hs : v x < 1) : v (D i x) < 1 := by
  by_cases e : x = 0
  · simp [e]
  obtain ⟨k,hk⟩ := p.decompose x e
  have b := hk.log i
  simp only [logcol,dl,hi,zero_div,mul_zero,sub_zero] at b
  rw [v.map_div,div_le_iff₀ (v.pos_iff.mpr e),one_mul] at b
  exact b.trans_lt hs

theorem Chart.cross {u w : F} (p : Chart v D π)
    (hu : v u = 1) (hw : v w = 1)
    (ha : v (x-u) < 1) (hb : v (t-w) < 1)
    (d0 : D 0 π = 1) (d1 : D 1 π = 0) (d2 : D 2 π = 0)
    (a1 : D 1 u = 1) (a2 : D 2 u = 0)
    (b1 : D 1 w = 0) (b2 : D 2 w = 1) :
    v (det (logcol D x) (fun i => D i π) (logcol D t)) = 1 := by
  have x1 := p.tangent_small 1 d1 ha
  have x2 := p.tangent_small 2 d2 ha
  have t1 := p.tangent_small 1 d1 hb
  have t2 := p.tangent_small 2 d2 hb
  rw [map_sub,a1] at x1
  rw [map_sub,a2,sub_zero] at x2
  rw [map_sub,b1,sub_zero] at t1
  rw [map_sub,b2] at t2
  have to_unit {r s : F} (h : v (r-s) < 1) (e : v s = 1) : v r = 1 := by
    have d := v.map_add_eq_of_lt_right (show v (r-s) < v s by rwa [e])
    rwa [sub_add_cancel,e] at d
  have xx := to_unit ha hu
  have tt := to_unit hb hw
  have good : v (logcol D x 1 * logcol D t 2) = 1 := by
    unfold logcol dl
    rw [v.map_mul,v.map_div,v.map_div,xx,tt,to_unit x1 v.map_one,to_unit t2 v.map_one]
    simp
  have small : v (logcol D x 2 * logcol D t 1) < 1 := by
    unfold logcol dl
    rw [v.map_mul,v.map_div,v.map_div,xx,tt,div_one,div_one]
    exact (mul_le_of_le_one_left zero_le x2.le).trans_lt t1
  unfold det
  dsimp only
  rw [d0,d1,d2]
  simp only [zero_mul,sub_zero,zero_sub,one_mul,mul_zero,neg_add_eq_sub]
  exact (v.map_sub_eq_of_lt_right (small.trans_eq good.symm)).trans good

theorem Chart.nonzero_mixed (p : Chart v D π) {s : F}
    (hord : ∀ n : ℤ, 0 < n → v (n : F) = 1)
    (hx : v x = 1) (ht : v t = 1)
    (hs : s ≠ 0) (hl : v s < 1)
    (cross : v (det (logcol D x) (fun i => D i π) (logcol D t)) = 1) :
    jac D x s t ≠ 0 := by
  intro e
  obtain ⟨n,hn,b⟩ := p.nonunit hs hl
  have h := det_regular (p.unit hx) b.log (p.unit ht)
  have he : det (logcol D x) (fun i => logcol D s i - (n : F) * logcol D π i) (logcol D t) =
       jac D x s t - (n : F)*jac D x π t := by
    unfold jac det
    ring
  have hh : det (logcol D x) (fun i => D i π) (logcol D t) = π*jac D x π t := by
    have d : (fun i => D i π) = fun i => π * logcol D π i := by
      funext i
      exact (mul_div_cancel₀ _ p.param_ne).symm
    rw [d]
    unfold jac det
    ring
  rw [he,e,zero_sub,v.map_neg,v.map_mul,hord n hn,one_mul] at h
  rw [hh,v.map_mul] at cross
  exact ((mul_le_of_le_one_right zero_le h).trans_lt p.param_small).ne cross

theorem Chart.force (p : Chart v D π)
    (hord : ∀ n : ℤ, 0 < n → v (n : F) = 1)
    (hx : v x = 1) (hy : y ≠ 0) (ht' : v t = 1)
    (hl : v (ht x y) < 1)
    (cross : v (det (logcol D x) (fun i => D i π) (logcol D t)) = 1)
    (hj : jac D x y t = 0) : ht x y = 0 := by
  by_contra e
  have x0 := v.pos_iff.mp (show 0 < v x by rw [hx];exact zero_lt_one)
  exact p.nonzero_mixed hord hx ht' e hl cross (by rw [log_minor D _ _ _ x0 hy,hj,mul_zero])

theorem cannot_invert (σ : F →+* F) (x y : F) (hσx : σ x = x⁻¹) (hσy : σ y = y⁻¹)
    (h : x⁻¹+y⁻¹-1 ≠ 0) : ht x y ≠ 0 := by
  unfold ht
  rw [one_div,one_div]
  intro e
  have e' := congrArg σ ((mul_eq_zero.mp e).resolve_right h)
  rw [map_sub,map_add,hσx,hσy,map_one,map_zero] at e'
  exact h e'

end BeilinsonSoule.Height
