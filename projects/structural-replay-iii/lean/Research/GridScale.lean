module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Grids

variable {F : Type*} [Field F]

def fstD (a b c x y z : F) := a+b+c-(x+y+z)
def sndD (a b c x y z : F) := a*b+a*c+b*c-(x*y+x*z+y*z)
def comp (q a b c x y z : F) :=
    (1-q*a)*(1-q*b)*(1-q*c) = (1-q*x)*(1-q*y)*(1-q*z)

variable {a b c x y z q : F}

theorem diff_expansion (hp : a*b*c = x*y*z) (t : F) :
    (1-t*x)*(1-t*y)*(1-t*z)-(1-t*a)*(1-t*b)*(1-t*c) =
      t*(fstD a b c x y z-t*sndD a b c x y z) := by
  unfold fstD sndD
  linear_combination t^3 * hp

theorem comp_iff (hp : a*b*c = x*y*z) (hq : q ≠ 0) :
    comp q a b c x y z ↔ fstD a b c x y z = q*sndD a b c x y z := by
  have H := diff_expansion hp q
  unfold comp
  rw [eq_comm, ← sub_eq_zero, H, mul_eq_zero, or_iff_right hq, sub_eq_zero]

theorem cubic_comparison (hp : a*b*c = x*y*z) (t : F) :
    (t-x)*(t-y)*(t-z)-(t-a)*(t-b)*(t-c) =
      t*(t*fstD a b c x y z-sndD a b c x y z) := by
  unfold fstD sndD
  linear_combination hp

theorem regular (hp : a*b*c = x*y*z) (hx : a ≠ x) (hy : a ≠ y) (hz : a ≠ z)
    (hq : q ≠ 0) (hc : comp q a b c x y z) :
    fstD a b c x y z ≠ 0 ∧ sndD a b c x y z ≠ 0 := by
  have H := (comp_iff hp hq).mp hc
  have hn : sndD a b c x y z ≠ 0 := by
    intro he
    have X := cubic_comparison hp a
    have ht := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy))
      (sub_ne_zero.mpr hz)
    simp only [H, he, mul_zero, sub_self, zero_mul, sub_zero] at X
    exact ht X
  exact ⟨H.symm ▸ mul_ne_zero hq hn, hn⟩

theorem unique_scale (hp : a*b*c = x*y*z) (hq : q ≠ 0)
    (hs : sndD a b c x y z ≠ 0) :
    comp q a b c x y z ↔ q = fstD a b c x y z / sndD a b c x y z := by
  rw [comp_iff hp hq, eq_div_iff hs, eq_comm]

theorem exists_unique_scale (hp : a*b*c = x*y*z) (hf : fstD a b c x y z ≠ 0)
    (hs : sndD a b c x y z ≠ 0) :
    ∃! t, t ≠ 0 ∧ comp t a b c x y z := by
  have ht := div_ne_zero hf hs
  exact ⟨_, ⟨ht, (unique_scale hp ht hs).mpr rfl⟩,
    fun _ h => (unique_scale hp h.1 hs).mp h.2⟩

theorem unit_transfer (h : comp q a b c x y z) (hx : a ≠ x) (hy : a ≠ y) (hz : a ≠ z)
    (hq : q ≠ 0) : 1-q*a ≠ 0 := by
  intro ha
  unfold comp at h
  rw [ha, zero_mul, zero_mul] at h
  have H (s : F) (hs : a ≠ s) : 1-q*s ≠ 0 := by
    intro u
    apply hs
    exact mul_left_cancel₀ hq ((sub_eq_zero.mp ha).symm.trans (sub_eq_zero.mp u))
  exact mul_ne_zero (mul_ne_zero (H _ hx) (H _ hy)) (H _ hz) h.symm

theorem reciprocal_fst (hp : a*b*c = x*y*z) (hu : a*b*c ≠ 0) :
    a*b*c * fstD a⁻¹ b⁻¹ c⁻¹ x⁻¹ y⁻¹ z⁻¹ = sndD a b c x y z := by
  have hu' := hp ▸ hu
  simp only [mul_ne_zero_iff] at hu hu'
  obtain ⟨⟨ha,hb⟩,hc⟩ := hu
  obtain ⟨⟨hx,hy⟩,hz⟩ := hu'
  unfold fstD sndD
  rw [mul_sub, hp]
  have E : x*y*z*(a⁻¹+b⁻¹+c⁻¹) = a*b+a*c+b*c := by
    rw [← hp]
    field_simp
    ring
  rw [E]
  congr 1
  field_simp
  ring

theorem reciprocal_snd (hp : a*b*c = x*y*z) (hu : a*b*c ≠ 0) :
    a*b*c * sndD a⁻¹ b⁻¹ c⁻¹ x⁻¹ y⁻¹ z⁻¹ = fstD a b c x y z := by
  have hu' := hp ▸ hu
  simp only [mul_ne_zero_iff] at hu hu'
  obtain ⟨⟨ha,hb⟩,hc⟩ := hu
  obtain ⟨⟨hx,hy⟩,hz⟩ := hu'
  unfold fstD sndD
  rw [mul_sub, hp]
  have E : x*y*z*(a⁻¹*b⁻¹+a⁻¹*c⁻¹+b⁻¹*c⁻¹) = a+b+c := by
    rw [← hp]
    field_simp
    ring
  rw [E]
  congr 1
  field_simp
  ring

theorem reciprocal_scale (hp : a*b*c = x*y*z) (hu : a*b*c ≠ 0) :
    fstD a⁻¹ b⁻¹ c⁻¹ x⁻¹ y⁻¹ z⁻¹ / sndD a⁻¹ b⁻¹ c⁻¹ x⁻¹ y⁻¹ z⁻¹ =
    (fstD a b c x y z / sndD a b c x y z)⁻¹ := by
  rw [inv_div, ← mul_div_mul_left _ _ hu, reciprocal_fst hp hu, reciprocal_snd hp hu]

end BeilinsonSoule.Grids
