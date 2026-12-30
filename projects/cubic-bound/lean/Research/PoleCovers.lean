module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! The two covers in ordinary field coordinates. -/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.PoleCovers

variable {k : Type} [Field k]

def data (u v U W h : k) :=
  (h*(U/u),h*((1-W)/(1-v)),h*((1-U)/(1-u)),h*(W/v),h,h*((U-W)/(u-v)))

theorem four (s t : k) (hs : s ≠ 0) (ht : t ≠ 0) (hs1 : s-1 ≠ 0)
    (v : k) (hv : v ≠ 0) (hv1 : v-1 ≠ 0) (he : v = s*(1-t^3)) :
    data s v ((s-v)/(v*(s-1))) (-(1/(s-1))) (v*(s-1)*t) =
      (t^4,-(s*v*t)/(v-1),-(s*(v-1)*t)/(s-1),-t,v*(s-1)*t,(t^2)⁻¹) := by
  have hd : s-v = s*t^3 := by rw [he]; ring
  have hx : s-v ≠ 0 := by rw [hd]; exact mul_ne_zero hs (pow_ne_zero _ ht)
  have hy : 1-v ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hv1).symm
  have hz : 1-s ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hs1).symm
  simp only [data,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,True.intro,?_⟩
  · rw [hd]
    field_simp
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
  · field_simp
    linear_combination -hd

theorem mixed (s t u v : k) (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : u=s^2) (hv : v=t^6)
    (hd : u-v ≠ 0) (hu1 : u-1 ≠ 0) (hv1 : v-1 ≠ 0) :
    data u v (-v/(u-v)) (v*(u-1)/(u-v)) ((u-v)/(s*t)) =
      (-(t^5)/s^3,s/t,-s/(t*(u-1)),(u-1)/(s*t),(u-v)/(s*t),-(s*t^5)/(u-v)) := by
  have hu0 : u ≠ 0 := by rw [hu]; exact pow_ne_zero _ hs
  have hv0 : v ≠ 0 := by rw [hv]; exact pow_ne_zero _ ht
  have hy : 1-v ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hv1).symm
  have hz : 1-u ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hu1).symm
  simp only [data,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,True.intro,?_⟩
  · field_simp
    rw [hu,hv]
    ring
  · field_simp
    rw [hu]
    ring
  · field_simp
    rw [hu]
    ring
  · field_simp
  · field_simp
    rw [hu,hv]
    ring

theorem root4 (u v t : k) (hu : u ≠ 0) (ht : t^3=1-v/u) :
    v = u*(1-t^3) := by rw [ht]; field_simp; ring

theorem recover4 (u v t : k) (hu : u ≠ 0) (ht : v = u*(1-t^3)) :
    t^3 = 1-v/u := by rw [ht]; field_simp; ring

theorem intermediate4 (u v U W : k) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u-1 ≠ 0) (d : u-v ≠ 0)
    (p : U=(u-v)/(v*(u-1))) (q : W= -(1/(u-1))) :
    ((U-W)/(u-v)) * (U/u) = (W/v)^2 := by
  rw [p,q]; field_simp; ring

theorem intermediate23 (u v U W : k) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u-1 ≠ 0) (g : 1-v ≠ 0) (d : u-v ≠ 0)
    (p : U= -v/(u-v)) (q : W=v*(u-1)/(u-v)) :
    (U-W)/(u-v)*((1-U)/(1-u))*(W/v) = -(U/u)*((1-W)/(1-v))^3 := by
  have hu1 : 1-u ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp h).symm
  rw [p,q]; field_simp; ring

end BeilinsonSoule.PoleCovers
