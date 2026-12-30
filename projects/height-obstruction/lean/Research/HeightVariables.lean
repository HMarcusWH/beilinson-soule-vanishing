module

public import Research.HeightQuotient
public import Research.HeightMinors
public import Mathlib.RingTheory.Derivation.MapCoeffs

/-! Lift two coefficient derivations and the parameter derivative. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Polynomial BeilinsonSoule.QuotientRule

namespace BeilinsonSoule.Height

noncomputable section


local instance (priority := 2500) {L : Type*} [Field L] : Algebra ℤ (RatFunc L) :=
  intAction (RatFunc L)

variable {K : Type*} [Field K]

def liftD (d : Derivation ℤ K K) (j : K) : Derivation ℤ (RatFunc K) (RatFunc K) :=
  let _ : Differential K := ⟨d⟩
  extendToRatFunc (Differential.implicitDeriv (C j))

theorem liftD_const (d : Derivation ℤ K K) (j a : K) :
    liftD d j (put (C a)) = put (C (d a)) := by
  let _ : Differential K := ⟨d⟩
  unfold liftD
  rw [lift_apply,Differential.implicitDeriv_C]
  rfl

theorem liftD_X (d : Derivation ℤ K K) (j : K) :
    liftD d j (put (X : K[X])) = put (C j) := by
  let _ : Differential K := ⟨d⟩
  unfold liftD
  rw [lift_apply,Differential.implicitDeriv_X]

def vars (a b : Derivation ℤ K K) : Frame (RatFunc K) :=
  fun i => if i = 0 then liftD 0 1 else if i = 1 then liftD a 0 else liftD b 0

theorem vars_X (a b : Derivation ℤ K K) :
    vars a b 0 (put (X : K[X])) = 1 := by
  rw [show vars a b 0 = liftD 0 1 by rfl,liftD_X,map_one,map_one]

theorem vars_tangent (a b : Derivation ℤ K K) (i : Fin 3) (h : i ≠ 0) :
    vars a b i (put (X : K[X])) = 0 := by
  unfold vars
  rw [ite_eq_right h]
  split <;> rw [liftD_X,map_zero,map_zero]

theorem vars_const (a b : Derivation ℤ K K) (u : K) :
    vars a b 0 (put (C u)) = 0 := by
  rw [show vars a b 0 = liftD 0 1 by rfl,liftD_const]
  simp

theorem vars_left (a b : Derivation ℤ K K) (u : K) :
    vars a b 1 (put (C u)) = put (C (a u)) :=
  liftD_const a 0 u

theorem vars_right (a b : Derivation ℤ K K) (u : K) :
    vars a b 2 (put (C u)) = put (C (b u)) :=
  liftD_const b 0 u

theorem vars_preserve (a b : Derivation ℤ K K) (i : Fin 3) (u : K) :
    ∃ c : K, vars a b i (put (C u)) = put (C c) := by
  by_cases e : i = 0
  · subst i
    exact ⟨0,by rw [vars_const,map_zero,map_zero]⟩
  by_cases f : i = 1
  · subst i
    exact ⟨a u,vars_left a b u⟩
  exact ⟨b u,by unfold vars;rw [ite_eq_right e, ite_eq_right f,liftD_const]⟩

end
end BeilinsonSoule.Height
