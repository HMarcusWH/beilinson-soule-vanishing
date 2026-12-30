module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! The quotient rule turns a polynomial derivation into a rational one. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Polynomial

namespace BeilinsonSoule.QuotientRule

noncomputable section

abbrev intAction (F : Type*) [Field F] : Algebra ℤ F := inferInstance

local instance (priority := 2500) {L : Type*} [Field L] : Algebra ℤ (RatFunc L) :=
  intAction (RatFunc L)

variable {K : Type*} [Field K]

abbrev put : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)

variable (d : Derivation ℤ K[X] K[X])

def apply (x : RatFunc K) : RatFunc K := (put (d x.num)-x * put (d x.denom))/put x.denom

theorem plain (x : RatFunc K) : x * put x.denom = put x.num :=
  (eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x))).mp
    (RatFunc.num_div_denom x).symm

theorem product (p q : K[X]) :
    put (d (p*q)) = put p * put (d q) + put q * put (d p) := by
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]

theorem rule (x : RatFunc K) (p q : K[X]) (e : x*put q = put p) :
    apply d x * put q + x * put (d q) = put (d p) := by
  have B : put x.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)
  have he : x.num*q = p*x.denom := RatFunc.algebraMap_injective K (by
    change put (x.num*q) = put (p*x.denom)
    rw [map_mul,map_mul,← plain,← e]
    ring)
  have h := congrArg (fun r => put (d r)) he
  rw [product, product,← plain,← e] at h
  have g : apply d x * put x.denom = put (d x.num)-x*put (d x.denom) :=
    div_mul_cancel₀ _ B
  apply mul_right_cancel₀ B
  linear_combination h + put q * g

theorem add (x y : RatFunc K) : apply d (x+y) = apply d x + apply d y := by
  have e : (x+y)*put (x.denom*y.denom) = put (x.num*y.denom+y.num*x.denom) := by
    rw [map_add,map_mul,map_mul,map_mul,← plain,← plain]
    ring
  have h := rule d _ _ _ e
  rw [map_add,map_add,product,product,product,map_mul,← plain,← plain] at h
  have hx := rule d _ _ _ (plain x)
  have hy := rule d _ _ _ (plain y)
  have bx : put x.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)
  have by' : put y.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero y)
  apply mul_right_cancel₀ (mul_ne_zero bx by')
  linear_combination h - put y.denom*hx - put x.denom*hy

theorem mul (x y : RatFunc K) : apply d (x*y) = x*apply d y + y*apply d x := by
  have e : (x*y)*put (x.denom*y.denom) = put (x.num*y.num) := by
    rw [map_mul,map_mul,← plain,← plain]
    ring
  have h := rule d _ _ _ e
  rw [product,product,map_mul,← plain,← plain] at h
  have hx := rule d _ _ _ (plain x)
  have hy := rule d _ _ _ (plain y)
  have bx : put x.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)
  have by' : put y.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero y)
  apply mul_right_cancel₀ (mul_ne_zero bx by')
  linear_combination h - y*put y.denom*hx - x*put x.denom*hy

def addHom : RatFunc K →+ RatFunc K where
  toFun := apply d
  map_zero' := by
    have e := add d 0 0
    rw [zero_add] at e
    exact (add_left_cancel (show apply d 0 + apply d 0 = apply d 0 + 0 by rw [← e, add_zero]))
  map_add' := add d

set_option backward.isDefEq.respectTransparency false in
def extendToRatFunc : Derivation ℤ (RatFunc K) (RatFunc K) :=
  Derivation.mk' (addHom d).toIntLinearMap (fun x y => mul d x y)

theorem lift_apply (p : K[X]) : extendToRatFunc d (put p) = put (d p) := by
  have h := rule d (put p) p 1 (by rw [map_one,mul_one])
  rw [map_one,d.map_one_eq_zero,map_zero,mul_zero,add_zero,mul_one] at h
  exact h

end
end BeilinsonSoule.QuotientRule
