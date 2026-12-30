module

public import Research.SixLabels

/-! Reconstruction and its homogeneity in the six entries. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.SixRecovery

open BeilinsonSoule.SixLabels

variable {k V : Type} [Field k] [AddCommGroup V]

theorem invariant (x y K t : k) (ht : t ≠ 0) : (t*x)*(t*y)/(t^2*K) = x*y/K := by
  by_cases hk : K = 0
  · simp [hk]
  field_simp

theorem label_scale (L : k → V) (x y z w r s K t : k) (ht : t ≠ 0) :
    labels L (t*x) (t*y) (t*z) (t*w) (t*r) (t*s) (t^2*K) = labels L x y z w r s K := by
  simp only [labels, invariant _ _ K t ht]

theorem label_swap (L : k → V) (x y z w r s K : k) :
    labels L y x z w r s K = labels L x y z w r s K := by
  unfold labels
  rw [mul_comm y x]
  abel

theorem label_cycle (L : k → V) (x y z w r s K : k) :
    labels L y z w r s x K = labels L x y z w r s K := by
  unfold labels
  rw [mul_comm y x, mul_comm z x, mul_comm w x, mul_comm r x, mul_comm s x]
  abel

variable (x y z w r s K : k) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (hw : w ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (hk : K ≠ 0)
    (hp : x*y*z*w*r*s = K^3)
include hx hy hz hw hr hs hk hp

theorem recover :
    let a := x
    let c := y
    let b := K/w
    let d := K/z
    let f := x*y*r/K
    let g := x*y*s/K
    a*c*b/(f*g) = z ∧ a*c*d/(f*g) = w ∧
    b*d*f/(f*g) = r ∧ b*d*g/(f*g) = s ∧ a*c*b*d/(f*g) = K := by
  dsimp only
  constructor
  · field_simp
    linear_combination -hp
  constructor
  · field_simp
    linear_combination -hp
  constructor
  · field_simp
    linear_combination -hp
  constructor
  · field_simp
    linear_combination -hp
  field_simp
  linear_combination -hp

theorem reconstruct (L : k → V) (h : residual x y z w r s K = 0) :
    col x y (K/w) (K/z) (x*y*r/K) (x*y*s/K) = 0 ∧
    labels L x y z w r s K = edgeSum L x y (K/w) (K/z) (x*y*r/K) (x*y*s/K) := by
  obtain ⟨e1,e2,e3,e4,e5⟩ := recover x y z w r s K hx hy hz hw hr hs hk hp
  have hb := div_ne_zero hk hw
  have hd := div_ne_zero hk hz
  have hf := div_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hr) hk
  have hg := div_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hs) hk
  have h0 := forward_balance x y _ _ _ _ hx hy hb hd hf hg
  have h1 := edge_formula x y _ _ _ _ hx hy hb hd hf hg L
  rw [e1,e2,e3,e4,e5,h] at h0
  rw [e1,e2,e3,e4,e5] at h1
  exact ⟨(div_eq_zero_iff.mp h0.symm).resolve_right (mul_ne_zero hf hg),h1⟩

theorem normalized (L : k → V) (h : residual x y z w r s K = 0)
    (odd : ∀ a b : k, a ≠ 0 → b ≠ 0 → L (a/b) = -L (b/a)) :
    five L x y (K/w) (K/z) (x*y*r/K) (x*y*s/K) = labels L x y z w r s K := by
  obtain ⟨_,eq⟩ := reconstruct x y z w r s K hx hy hz hw hr hs hk hp L h
  rw [eq]
  exact five_edges _ _ _ _ _ _ hx hy (div_ne_zero hk hw) (div_ne_zero hk hz)
    (div_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hr) hk)
    (div_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hs) hk) L odd

end BeilinsonSoule.SixRecovery
