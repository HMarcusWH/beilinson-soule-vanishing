module

public import Research.HeightEqual
public import Research.HeightVariables

/-! No rational lift of one generic mixed block with its triangle product fixed. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1300000

open Polynomial BeilinsonSoule.QuotientRule

namespace BeilinsonSoule.Height

noncomputable section


local instance (priority := 2500) {L : Type*} [Field L] : Algebra ℤ (RatFunc L) :=
  intAction (RatFunc L)

variable {K : Type*} [Field K]

theorem adapted_vars (a b : Derivation ℤ K K) : Adapted (vars a b) where
  dx := vars_X a b
  const := vars_const a b
  tangentX := vars_tangent a b
  preserve := vars_preserve a b

def Independent (u w : K) : Prop :=
  ∃ a b : Derivation ℤ K K, a u = 1 ∧ b u = 0 ∧ a w = 0 ∧ b w = 1

theorem pair_generic :
    Independent (RatFunc.C (RatFunc.X : RatFunc K) : RatFunc (RatFunc K)) RatFunc.X := by
  let a : Derivation ℤ (RatFunc K) (RatFunc K) := liftD 0 1
  refine ⟨liftD a 0,liftD 0 1,?_,?_,?_,?_⟩
  · have h : a RatFunc.X = 1 := vars_X (0 : Derivation ℤ K K) 0
    change liftD a 0 (put (C RatFunc.X)) = 1
    rw [liftD_const,h,map_one,map_one]
  · change liftD 0 1 (put (C RatFunc.X)) = 0
    rw [liftD_const]
    simp
  · change liftD a 0 (put (X : (RatFunc K)[X])) = 0
    rw [liftD_X,map_zero,map_zero]
  · change liftD 0 1 (put (X : (RatFunc K)[X])) = 1
    rw [liftD_X,map_one,map_one]

variable [CharZero K]

def Starts (u : K) (x : RatFunc K) : Prop := origin K (x - RatFunc.C u) < 1

theorem no_equal_height {u w : K} (h : Independent u w) {x y t z : RatFunc K}
    (σ : RatFunc K →+* RatFunc K) (hx : Starts u x) (hy : Starts (1-u) y)
    (ht0 : Starts w t) (hz : z ≠ 0) (hσx : σ x = x⁻¹) (hσy : σ y = y⁻¹) :
    ht x y ≠ ht t z := by
  obtain ⟨a,b,au,bu,aw,bw⟩ := h
  have hu : u ≠ 0 := by intro e;rw [e,map_zero] at au;exact zero_ne_one au
  have hc : 1-u ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,a.map_one_eq_zero] at au
    exact zero_ne_one au
  have hw : w ≠ 0 := by intro e;rw [e,map_zero] at bw;exact zero_ne_one bw
  apply (adapted_vars a b).no_generic σ hu hc hw _ _ _ _ hx hy ht0 hz hσx hσy
  · change vars a b 1 (put (C u)) = 1
    rw [vars_left,au,map_one,map_one]
  · change vars a b 2 (put (C u)) = 0
    rw [vars_right,bu,map_zero,map_zero]
  · change vars a b 1 (put (C w)) = 0
    rw [vars_left,aw,map_zero,map_zero]
  · change vars a b 2 (put (C w)) = 1
    rw [vars_right,bw,map_one,map_one]

theorem mixed_variables {x y t z : RatFunc (RatFunc (RatFunc K))}
    (σ : RatFunc (RatFunc (RatFunc K)) →+* RatFunc (RatFunc (RatFunc K)))
    (hx : Starts (RatFunc.C (RatFunc.X : RatFunc K)) x) (hy : Starts (1-RatFunc.C (RatFunc.X : RatFunc K)) y)
    (ht0 : Starts (RatFunc.X : RatFunc (RatFunc K)) t) (hz : z ≠ 0) (hσx : σ x = x⁻¹) (hσy : σ y = y⁻¹) :
    ht x y ≠ ht t z :=
  no_equal_height pair_generic σ hx hy ht0 hz hσx hσy

end
end BeilinsonSoule.Height
