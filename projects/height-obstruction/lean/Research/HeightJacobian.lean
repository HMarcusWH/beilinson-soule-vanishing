module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-! Explicit Jacobian ideal and reciprocal equations for the mixed family. -/
@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Height

variable {F : Type*} [Field F]

def ht (x y : F) := (x+y-1)*(1/x+1/y-1)

def grad (x y : F) := (1-y)*(x^2+y)/(x*y)

def g (x : F) := (x-1)*(x^3+1)

def gp (x : F) := 4*x^3-3*x^2+1

def A (x y : F) := x^2*y+x^2-2*x*y-x+y

def B (x y : F) := -x^3+x^2-x*y+y-1

theorem eliminate (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    g x = y*(A x y*grad x y+B x y*grad y x) := by
  unfold g A B grad
  field_simp
  ring

theorem bezout (x : F) :
    (-4*x^2-5*x-6)*g x+(x^3+x^2+x)*gp x = 6 := by
  unfold g gp
  ring

theorem grad_inv (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    grad x⁻¹ y⁻¹ = -grad x y := by
  unfold grad
  field_simp
  ring

theorem ht_inv (x y : F) :
    ht x⁻¹ y⁻¹ = ht x y := by
  simp only [ht, one_div, inv_inv, mul_comm]

theorem ht_cross (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    ht x y = 3 - (x + 1/y + (-y/x) + 1/x + y + (-x/y)) := by
  unfold ht
  field_simp
  ring

theorem endpoint_grad (x : F) (hx : x ≠ 0) (hc : 1-x ≠ 0) :
    grad (1-x) x = (x^2-x+1)/x := by
  unfold grad
  field_simp
  ring

variable (d : Derivation ℤ F F)

def dl (x : F) := d x / x

theorem on_inv (x : F) (hx : x ≠ 0) : d x⁻¹ = -(d x)/x^2 := by
  have e := d.leibniz_of_mul_eq_one (inv_mul_cancel₀ hx)
  rw [e, smul_eq_mul]
  field_simp

theorem on_ht (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    d (ht x y) = grad x y * dl d x + grad y x * dl d y := by
  unfold ht dl grad
  simp only [one_div, Derivation.leibniz, smul_eq_mul, map_sub, map_add,
    d.map_one_eq_zero, on_inv d x hx, on_inv d y hy]
  field_simp
  ring

theorem on_g (x : F) : d (g x) = gp x * d x := by
  unfold g gp
  simp only [pow_succ, pow_zero, Derivation.leibniz, smul_eq_mul, map_sub, map_add,
    d.map_one_eq_zero]
  ring

theorem g_dl (x : F) (hx : x ≠ 0) (hp : gp x ≠ 0) :
    dl d x = g x / (x * gp x) * dl d (g x) := by
  by_cases hg : g x = 0
  · have e := on_g d x
    rw [hg,map_zero] at e
    unfold dl
    rw [(mul_eq_zero.mp e.symm).resolve_left hp, hg]
    simp
  unfold dl
  rw [on_g]
  field_simp

theorem dl_mul (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    dl d (x*y) = dl d x + dl d y := by
  unfold dl
  rw [d.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem dl_inv (x : F) : dl d x⁻¹ = -dl d x := by
  by_cases h : x = 0
  · simp [dl,h]
  unfold dl
  rw [on_inv _ _ h]
  field_simp

end BeilinsonSoule.Height
