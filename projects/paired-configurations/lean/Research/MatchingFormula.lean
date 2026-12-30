module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

/-!
Passage from a paired cycle to one fixed marking and to a linear
combination of three matchings. All geometric inputs are hypotheses.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.MatchingFormula

variable {U V W H X Y : Type}
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] [AddCommGroup H] [Module ℚ H]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

theorem realize (ev : V →ₗ[ℚ] X) (i : V →ₗ[ℚ] U) (d : W →ₗ[ℚ] H)
    (toFace : U →ₗ[ℚ] H) (paired : X →ₗ[ℚ] H)
    (cover : ∀ v, toFace (i v) = paired (ev v))
    (p : Y →ₗ[ℚ] U) (cells : Y →ₗ[ℚ] W)
    (boundary : ∀ y, d (cells y) = toFace (p y))
    (v : V) (hv : ev v = 0) (y : Y) (e : p y = i v) :
    d (cells y) = 0 := by
  rw [boundary,e,cover,hv,map_zero]

theorem recover (ev : V →ₗ[ℚ] X) (i : V →ₗ[ℚ] U)
    (toClass : V →ₗ[ℚ] H) (G : U →ₗ[ℚ] V) (B : X →ₗ[ℚ] H)
    (correction : ∀ v, toClass (v + (1/2:ℚ) • G (i v)) = B (ev v))
    (v : V) (h : ev v = 0) :
    toClass v = (-1/2:ℚ) • toClass (G (i v)) := by
  have e := correction v
  rw [map_add,map_smul,h,map_zero] at e
  calc
    _ = toClass v - (toClass v + (1/2:ℚ) • toClass (G (i v))) := by rw [e,sub_zero]
    _ = _ := by module

def mix (p q r : V) := (3:ℚ) • p + q - (2:ℚ) • r

theorem map_mix (D : V →ₗ[ℚ] W) (p q r : V) :
    D (mix p q r) = mix (D p) (D q) (D r) := by
  simp only [mix,map_add,map_sub,map_smul]

theorem zero_boundary (D : V →ₗ[ℚ] W) (p q r : V) (a b : W)
    (hp : D p = -(2:ℚ) • a) (hq : D q = -(4:ℚ) • b)
    (hr : D r = -(3:ℚ) • a - (2:ℚ) • b) : D (mix p q r) = 0 := by
  rw [map_mix,hp,hq,hr,mix]
  module

theorem project (D : V →ₗ[ℚ] W) (p q r : V) (a : W)
    (hp : D p = a) (hq : D q = a) (hr : D r = a) :
    D (mix p q r) = (2:ℚ) • a := by
  rw [map_mix,hp,hq,hr,mix]
  module

theorem difference (L R : V →ₗ[ℚ] W) (p : V) (a : W)
    (hL : L p = (2:ℚ) • a) (hR : R p = (2:ℚ) • (-a)) :
    L p - R p = (4:ℚ) • a := by
  rw [hL,hR]
  module

theorem surviving (D : V →ₗ[ℚ] W) (p q r : V) (x : W)
    (hp : D p = 0) (total : D (mix p q r) = (4:ℚ) • x) :
    x = (1/4:ℚ) • (D q - (2:ℚ) • D r) := by
  rw [map_mix,hp,mix,smul_zero,zero_add] at total
  rw [total]
  module

theorem coefficient (x y z : ℚ) (a : 2*x + 3*z = 0) (b : 4*y + 2*z = 0) :
    x = 3*y ∧ z = -2*y := by
  constructor
  · linear_combination a/2 - 3*b/4
  · linear_combination b/2

theorem unique_normalization (x y z : ℚ) (a : 2*x + 3*z = 0)
    (b : 4*y + 2*z = 0) (h : x+y+z = 2) :
    x = 3 ∧ y = 1 ∧ z = -2 := by
  obtain ⟨rfl,rfl⟩ := coefficient x y z a b
  have hy : y = 1 := by linear_combination h/2
  rw [hy]
  norm_num

end BeilinsonSoule.MatchingFormula
