module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The transposition of the last two marks, and the five aligned cases. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.PentadExchange

variable {k V : Type} [Field k] [AddCommGroup V] [Module ℚ V]

def lam (a : k → V) (x y : k) := a y - a x - a (y/x)

def dist (a : k → V) (w : k) := a w + a (-w) - (1/2 : ℚ) • a (w^2)

def cross (u v : k) := v*(1-u)/(u*(1-v))

theorem cross_product (u v : k) : cross u v = ((1-u)/(1-v))/(u/v) := by
  simp [cross,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem reverse (u v : k) : cross v u = (cross u v)⁻¹ := by simp [cross]

theorem affine (u v t : k) :
    u+(v-u)*(1-t) = v+(u-v)*t := by ring

omit [Module ℚ V] in
theorem inverse (a : k → V) (h : ∀ t, a t⁻¹ = -a t) (x y : k) :
    lam a x⁻¹ y⁻¹ = -lam a x y := by
  rw [lam,lam,show y⁻¹/x⁻¹ = (y/x)⁻¹ by simp [div_eq_mul_inv,mul_comm],h,h,h]
  abel

theorem norm_label (a : k → V) (h : ∀ t, a t⁻¹ = -a t) (x : k) :
    lam a (x^2) (-x) = (2:ℚ) • (dist a x - a x) := by
  have he : (-x)/(x^2) = (-x)⁻¹ := by
    by_cases hx : x = 0
    · simp [hx]
    · field_simp
  rw [lam,he,h,dist]
  module

theorem transposition (a : k → V) (h : ∀ t, a t⁻¹ = -a t) (x y : k) :
    lam a x y - lam a x⁻¹ y⁻¹
      + lam a ((x⁻¹)^2) (-(x⁻¹)) - lam a ((y/x)^2) (-(y/x)) + lam a (y^2) (-y)
      = (2:ℚ) • (dist a y + dist a x⁻¹ - dist a (y/x)) := by
  rw [inverse a h,norm_label a h,norm_label a h,norm_label a h,lam,h]
  module

omit [Module ℚ V] in
theorem aligned (a : k → V) (h : ∀ t, a t⁻¹ = -a t)
    (x y z : k) (hx : x ≠ 0) (hy : y ≠ 0) :
    -lam a x y + lam a x z - lam a (x/y) (z/y) + lam a y⁻¹ (z/y) = 0 := by
  have e : z/y/(x/y) = z/x := by field_simp
  have f : z/y/y⁻¹ = z := by field_simp
  simp only [lam,e,f]
  rw [show x/y = (y/x)⁻¹ by simp,h,h]
  abel

theorem telescope (a : k → V) (h : ∀ t, a t⁻¹ = -a t)
    {I : Type} [Fintype I] (w : I → ℚ) (x y : I → k)
    (first : ∑ i, w i • dist a (x i)⁻¹ = 0)
    (second : ∑ i, w i • dist a (y i) = 0)
    (third : ∑ i, w i • dist a (y i / x i) = 0) :
    ∑ i, w i • (lam a (x i) (y i) - lam a (x i)⁻¹ (y i)⁻¹
      + lam a (((x i)⁻¹)^2) (-((x i)⁻¹))
      - lam a ((y i / x i)^2) (-(y i / x i))
      + lam a ((y i)^2) (-(y i))) = 0 := by
  simp_rw [transposition a h,smul_comm (w _) (2:ℚ)]
  rw [← Finset.smul_sum]
  simp only [smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    first,second,third,add_zero,sub_zero,smul_zero]

end BeilinsonSoule.PentadExchange
