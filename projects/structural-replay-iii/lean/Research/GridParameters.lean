module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Grids

variable {F : Type*} [Field F] {u v s k l a b x y c : F}

theorem parameter_laws (hu : u ≠ 0) (hv : v ≠ 0)
    (hs : s = u*v) (h : s ≠ 1) (hk : k = (u-1)/(s-1))
    (hl : l = (u⁻¹-1)/(s⁻¹-1)) :
    l = v*k ∧ 1-l = (1-k)/u := by
  subst s k l
  have H := sub_ne_zero.mpr h
  have H' : 1-u*v ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem recover_u (hl : 1-l=(1-k)/u) (hu : u ≠ 0) (hh : 1-l ≠ 0) :
    (1-k)/(1-l)=u := by
  apply (div_eq_iff hh).mpr
  rw [hl,mul_div_cancel₀ _ hu]

theorem recover_v (hl : l=v*k) (hk : k ≠ 0) : l/k=v := by
  rw [hl, mul_div_cancel_right₀ _ hk]

theorem recover_parameter (hk : k ≠ 0) (hl : 1-l ≠ 0)
    (hu : u=(1-k)/(1-l)) (hv : v=l/k) :
    u-1=k*(u*v-1) := by
  rw [hu,hv]
  field_simp
  ring

theorem reciprocal_parameter (hu : u=(1-k)/(1-l)) (hv : v=l/k) :
    (1-l)/(1-k)=u⁻¹ ∧ k/l=v⁻¹ := by simp [hu,hv]

theorem background_product (u v a b : F) :
    1*(a*u)*(b*u*v)=(u*v)*a*(b*u) := by ring

theorem background_sum (h : u-1=k*(u*v-1)) (a b : F) :
    (1+a*u+b*u*v)-(u*v+a+b*u)=(1-u*v)*(1-a*k-b*(1-k)) := by
  linear_combination (a-b)*h

theorem background_pin (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) :
    a/1=a ∧ (u*v)/(b*u*v)=b⁻¹ ∧ (b*u)/1=b*u ∧ (u*v)/(a*u)=v/a := by
  refine ⟨div_one _, ?_, div_one _, ?_⟩ <;> field_simp

theorem parameter_of_scale (h : a ≠ b) (c : F) :
    let k := (1-b-c⁻¹)/(a-b)
    1-a*k-b*(1-k)=c⁻¹ := by
  dsimp
  have H := sub_ne_zero.mpr h
  field_simp
  ring

theorem parameter_unique (h : a ≠ b) (h' : 1-a*k-b*(1-k)=c⁻¹) :
    k=(1-b-c⁻¹)/(a-b) := by
  rw [eq_div_iff (sub_ne_zero.mpr h)]
  linear_combination -h'

theorem background_scale (hs : (1:F)-u*v ≠ 0) (hc : 1-a*k-b*(1-k)=c⁻¹)
    (h : u-1=k*(u*v-1)) :
    (1-u*v)/((1+a*u+b*u*v)-(u*v+a+b*u))=c := by
  rw [background_sum h,hc]
  by_cases H : c = 0
  · simp [H]
  field_simp

end BeilinsonSoule.Grids
