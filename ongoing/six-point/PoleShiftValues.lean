import PoleShift

/-!
Coefficient readout for the shift and its inverse. The transferred block is finite-dimensional.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open Matrix Polynomial WeightProof.Integral WeightProof.Polar

variable {m : ℕ}


theorem low_zero (x : Full F m) :
    low ((shiftUnit F m).val x) 0 = high x 0 := by
  funext i
  simp [shiftUnit,low,high,up_lo,raise]

theorem low_succ (x : Full F m) (n : ℕ) :
    low ((shiftUnit F m).val x) (n+1) = low x n := by
  funext i
  simp [shiftUnit,low,up_lo,raise,coeff_X_mul]

theorem high_up (x : Full F m) (n : ℕ) :
    high ((shiftUnit F m).val x) n = high x (n+1) := by
  funext i
  simp [shiftUnit,high,up_hi,coeff_divX]

theorem shift_tip (x : Full F m) :
    (shiftUnit F m).val x (tip m) = x (tip m) := rfl

theorem low_down (x : Full F m) (n : ℕ) :
    low ((shiftUnit F m).inv x) n = low x (n+1) := by
  rw [← low_succ,← Module.End.mul_apply,Units.val_inv,Module.End.one_apply]

theorem high_down_zero (x : Full F m) :
    high ((shiftUnit F m).inv x) 0 = low x 0 := by
  rw [← low_zero,← Module.End.mul_apply,Units.val_inv,Module.End.one_apply]

theorem high_down_succ (x : Full F m) (n : ℕ) :
    high ((shiftUnit F m).inv x) (n+1) = high x n := by
  rw [← high_up,← Module.End.mul_apply,Units.val_inv,Module.End.one_apply]

theorem down_tip (x : Full F m) :
    (shiftUnit F m).inv x (tip m) = x (tip m) := rfl

def residuePort (F : Type) [Field F] (m : ℕ) : Port F (Fin m → F) (Full F m) where
  enter := {
    toFun := fun x => triple (fun i => C (x i)) 0 0
    map_add' := by
      intro x y
      apply tags_ext <;> simp [at_lo,at_hi,at_tip]
    map_smul' := by
      intro c x
      change _ = c • _
      apply tags_ext <;> simp [at_lo,at_hi,at_tip,smul_eq_C_mul] }
  leave := {
    toFun := fun x => low x 0
    map_add' := by intro x y; funext i; simp [low]
    map_smul' := by intro c x; funext i; simp [low] }
  back := by
    intro x
    funext i
    simp [low,at_lo]

theorem put_low_zero (u : Module.End F (Fin m → F)) (x : Full F m) :
    low (putAt (residuePort F m) u x) 0 = u (low x 0) := by
  funext i
  simp [low,putAt_apply,residuePort,at_lo]

theorem put_low_succ (u : Module.End F (Fin m → F)) (x : Full F m) (n : ℕ) :
    low (putAt (residuePort F m) u x) (n+1) = low x (n+1) := by
  funext i
  simp [low,putAt_apply,residuePort,at_lo]

theorem put_high (u : Module.End F (Fin m → F)) (x : Full F m) (n : ℕ) :
    high (putAt (residuePort F m) u x) n = high x n := by
  funext i
  simp [high,putAt_apply,residuePort,at_hi]

theorem put_tip (u : Module.End F (Fin m → F)) (x : Full F m) :
    putAt (residuePort F m) u x (tip m) = x (tip m) := by
  simp [putAt_apply,residuePort,at_tip]

#print axioms low_zero
#print axioms low_succ
#print axioms high_up
#print axioms shift_tip
#print axioms low_down
#print axioms high_down_zero
#print axioms high_down_succ
#print axioms down_tip
#print axioms put_low_zero
#print axioms put_low_succ
#print axioms put_high
#print axioms put_tip

end WeightProof.Pole
