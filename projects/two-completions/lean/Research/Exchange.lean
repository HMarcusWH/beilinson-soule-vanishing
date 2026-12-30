module

public import Research.ProductMarks
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp

/-! Regularity after a transvection with a simple pole. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.Exchange

open Marks

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
  (ω : V →ₗ[k] V →ₗ[k] k)

theorem product (halt : ∀ a, ω a a = 0) (v z x : V) (t b : k) :
    ω (v + t • z) (shear ω v (-b/t) x) =
      ω v x + t * ω z x + (b/t) * t * ω v z * ω v x := by
  simp only [shear,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,halt,skew ω halt v z]
  ring

theorem clear (halt : ∀ a, ω a a = 0) (v z x : V) (t a b c r : k)
    (ht : t ≠ 0) (hc : ω v z = c + t*r) (hb : b*(1-a*c) = a) :
    shear ω (v + t • z) (a/t) (shear ω v (-b/t) x) =
      x + (a*ω z x + a*b*r*ω v x) • v +
        (a*(ω v x + t*ω z x + b*ω v z*ω v x)) • z := by
  rw [shear, product ω halt, div_mul_cancel₀ _ ht, shear, smul_add, smul_smul]
  have e : -b / t * ω v x + a / t * (ω v x + t * ω z x + b * ω v z * ω v x) =
      a * ω z x + a * b * r * ω v x := by
    rw [hc]
    field_simp
    linear_combination -(ω v x)*hb
  have f : a/t * (ω v x + t * ω z x + b * ω v z * ω v x) * t =
      a * (ω v x + t * ω z x + b * ω v z * ω v x) := by
    field_simp
  rw [f, ← add_assoc, add_assoc x, ← add_smul, e]

theorem unique (a b c : k) (h : 1-a*c ≠ 0) :
    b*(1-a*c) = a ↔ b = a/(1-a*c) := (eq_div_iff h).symm

theorem impossible (a b c : k) (h : a*c = 1) : b*(1-a*c) ≠ a := by
  rw [h,sub_self,mul_zero]
  intro e
  rw [← e,zero_mul] at h
  exact zero_ne_one h

theorem updated (halt : ∀ a, ω a a = 0) (v z : V) (t b : k) (ht : t ≠ 0) :
    shear ω v (b/t) (v + t • z) = (1 + b*ω v z) • v + t • z := by
  simp only [shear,map_add,map_smul,smul_eq_mul,halt,zero_add]
  rw [← mul_assoc,div_mul_cancel₀ _ ht,add_smul,one_smul,add_right_comm]

theorem leading (a b c : k) (hb : b*(1-a*c) = a) :
    (1+b*c)*(1-a*c) = 1 := by
  linear_combination c*hb

theorem active (halt : ∀ a, ω a a = 0) (v z : V) (b r : k) :
    label ω ((1 + b*ω v z) • v, z + r • v) =
      ((1+b*ω v z) • v, (1+b*ω v z) * ω v z) := by
  simp [label, halt]

theorem active_frac (a b c : k) (h : 1-a*c ≠ 0) (hb : b*(1-a*c) = a) :
    1+b*c = 1/(1-a*c) ∧ (1+b*c)*c = c/(1-a*c) := by
  have e := (eq_div_iff h).mpr (leading a b c hb)
  exact ⟨e,by rw [e]; ring⟩

theorem other (halt : ∀ a, ω a a = 0) (v u w : V) (t b : k) :
    label ω (shear ω v (b/t) u,
        shear ω v (b/t) w - (b/t^2 * ω v u) • v) =
      (shear ω v (b/t) u, ω u w + b * (ω v u/t)^2) := by
  simp only [label,map_sub,map_smul,smul_eq_mul,symplectic ω halt]
  have e : ω (shear ω v (b/t) u) v = -ω v u := by
    simp [shear,halt,skew ω halt v u]
  rw [e]
  congr 1
  ring

theorem w_special (c : k) (hc : c ≠ 0) :
    1/(1-(c+1)) = -1/c ∧ (c+1)/(1-(c+1))+1 = -1/c := by
  rw [show 1-(c+1) = -c by ring]
  constructor <;> field_simp
  ring

theorem twice (c : k) : -1/(-1/c) = c := by simp

theorem generic_flip (halt : ∀ a, ω a a = 0) (v u : V) (t c : k) (hc : c ≠ 0) :
    shear ω ((-1/c) • v) ((-1/(-1/c))/t) (shear ω v ((-1/c)/t) u) = u := by
  simp only [shear,map_smul,map_add,LinearMap.smul_apply,smul_eq_mul,halt,
    mul_zero,add_zero,smul_smul,twice]
  have e : c/t * (-1/c * ω v u) * (-1/c) = -((-1/c)/t*ω v u) := by
    field_simp
  rw [e, neg_smul, add_neg_cancel_right]

theorem flip_at (v : V) (c : k) (hc : c ≠ 0) :
    (-1/(-1/c)) • ((-1/c) • v) = -v := by
  rw [twice, smul_smul, show c*(-1/c) = -1 by field_simp, neg_one_smul]

theorem flip_derivative (c w t : k) (hc : c ≠ 0) :
    (-1/c)*(w/t)^2 + (-1/(-1/c))*((-1/c*w)/t)^2 = 0 := by
  rw [twice]
  field_simp
  ring

end BeilinsonSoule.Exchange
