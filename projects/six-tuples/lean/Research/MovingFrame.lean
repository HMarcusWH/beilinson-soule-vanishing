module

public import Research.SixLabels

/-! Reconstruction of two moving coordinates from the six slope variables. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace BeilinsonSoule.MovingFrame

open BeilinsonSoule.SixLabels

variable {k : Type} [Field k]

def left (a b f : k) := (f-b)/(a-b)
def right (c d f : k) := (f-c)/(d-c)

theorem left_b (a b f : k) (h : a ≠ b) :
    (a-b)*left a b f = f-b := by
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr h)

theorem right_c (c d f : k) (h : d ≠ c) :
    (d-c)*right c d f = f-c := by
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr h)

theorem compat (a c b d f g u v : k)
    (hu : (a-b)*u = f-b) (hv : (d-c)*v = f-c) :
    col a c b d f g =
    (a-b)*(d-c)*((a-g)*u-(d-g)*v) := by
  unfold col
  linear_combination -(d-c)*(a-g)*hu + (a-b)*(d-g)*hv

theorem reconstruct (a c b d f g : k)
    (hab : a ≠ b) (hdc : d ≠ c) (h : col a c b d f g = 0) :
    (a-g)*left a b f = (d-g)*right c d f := by
  rw [compat a c b d f g _ _ (left_b a b f hab) (right_c c d f hdc)] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hdc)))

theorem separated (a d g u v : k) (ha : a ≠ d) (hu : u ≠ 0)
    (h : (a-g)*u = (d-g)*v) : u ≠ v := by
  intro e
  subst v
  exact ha (sub_left_inj.mp (mul_right_cancel₀ hu h))

theorem separated_second (a d g u v : k) (hg : g ≠ 0) (huv : u ≠ v)
    (h : (a-g)*u = (d-g)*v) : a*u ≠ d*v := by
  intro e
  apply huv
  apply mul_left_cancel₀ hg
  linear_combination e - h

theorem complement (a b f u : k) (hu : (a-b)*u = f-b) :
    f-a*u = b*(1-u) := by
  linear_combination -hu

theorem avoid (a b f u : k) (hf : f ≠ b) (ha : a ≠ f)
    (hu : (a-b)*u = f-b) : u ≠ 0 ∧ u ≠ 1 := by
  constructor
  · intro h
    subst u
    rw [mul_zero] at hu
    exact hf (sub_eq_zero.mp hu.symm)
  · intro h
    subst u
    rw [mul_one] at hu
    exact ha (sub_left_inj.mp hu)

theorem ratio_left (a b f u : k) (hf : f ≠ 0)
    (h : (a-b)*u = f-b) (hu : u ≠ 1) :
    (1-(a/f)*u)/(1-u) = b/f := by
  have h1 := sub_ne_zero.mpr (Ne.symm hu)
  field_simp
  linear_combination -h

theorem ratio_diag (a d f g u v : k) (hf : f ≠ 0)
    (huv : u ≠ v) (h : (a-g)*u = (d-g)*v) :
    ((a/f)*u-(d/f)*v)/(u-v) = g/f := by
  have hv := sub_ne_zero.mpr huv
  field_simp
  linear_combination h

theorem inverse_left (a b f : k) (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : f ≠ 0) (hab : a ≠ b) :
    left a⁻¹ b⁻¹ f⁻¹ = (a/f)*left a b f := by
  have h1 := sub_ne_zero.mpr hab
  have h2 := sub_ne_zero.mpr (fun h : a⁻¹ = b⁻¹ => hab (inv_injective h))
  unfold left
  apply (div_eq_iff h2).mpr
  field_simp
  ring

theorem five_units (a c b d f g u v : k)
    (hf : f ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (hu : (a-b)*u = f-b) (hv : (d-c)*v = f-c)
    (he : (a-g)*u = (d-g)*v) :
    col a c b d f g = 0 ∧ f-a*u = b*(1-u) ∧ f-d*v = c*(1-v) ∧
      a*u-d*v = g*(u-v) ∧
      (((d/f)*(b/f))/((a/f)*(c/f)) = b*d/(a*c)) ∧
      (g/f)/((a/f)*(c/f)) = f*g/(a*c) := by
  refine ⟨?_, complement _ _ _ _ hu, complement _ _ _ _ hv, ?_, ?_, ?_⟩
  · rw [compat _ _ _ _ _ _ _ _ hu hv, he, sub_self, mul_zero]
  · linear_combination he
  · field_simp
  · field_simp

end BeilinsonSoule.MovingFrame
