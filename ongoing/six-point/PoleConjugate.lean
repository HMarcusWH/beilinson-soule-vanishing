import PoleDiagonal

/-!
Sliding the constant action past the balanced shift removes exactly one copy.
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


open PolyRep Stable
open Matrix Polynomial WeightProof.Integral WeightProof.Polar

variable {m : ℕ}


def after (F : Type) [Field F] (m : ℕ) : Single F m →* (Board F (Tags m))ˣ :=
  (MulAut.conj (shiftUnit F m)).toMonoidHom.comp (constantUnit F m)

def singleAction (F : Type) [Field F] (m : ℕ) : Single F m →* (Board F (Tags m))ˣ :=
  (extend (residuePort F m)).comp (convertGL F m)

theorem after_shift (g : Single F m) :
    shiftUnit F m * constantUnit F m g = after F m g * shiftUnit F m := by
  change _ = shiftUnit F m * _ * (shiftUnit F m)⁻¹ * shiftUnit F m
  rw [mul_assoc,inv_mul_cancel,mul_one]

theorem after_val (g : Single F m) (x : Full F m) :
    (after F m g).val x =
      (shiftUnit F m).val ((constantUnit F m g).val ((shiftUnit F m).inv x)) := rfl

theorem after_low (g : Single F m) (x : Full F m) :
    low ((after F m g).val x) 0 = low x 0 := by
  rw [after_val,low_zero,const_high,high_down_zero]

theorem after_succ (g : Single F m) (x : Full F m) (n : ℕ) :
    low ((after F m g).val x) (n+1) = (convertGL F m g).val (low x (n+1)) := by
  rw [after_val,low_succ,const_low,low_down]

theorem after_high (g : Single F m) (x : Full F m) (n : ℕ) :
    high ((after F m g).val x) n = high x n := by
  rw [after_val,high_up,const_high,high_down_succ]

theorem after_tip (g : Single F m) (x : Full F m) :
    (after F m g).val x (tip m) = C ((basePart F m g).val.det⁻¹) * x (tip m) := by
  rw [after_val,shift_tip,const_tip,down_tip]

theorem singleAction_val (g : Single F m) :
    (singleAction F m g).val = putAt (residuePort F m) (convertGL F m g).val := rfl

theorem after_commute (g h : Single F m) :
    Commute (after F m g) (singleAction F m h) := by
  apply Units.ext
  apply LinearMap.ext
  intro x
  rw [Units.val_mul,Units.val_mul,Module.End.mul_apply,Module.End.mul_apply,singleAction_val]
  apply full_ext
  · intro n
    cases n with
    | zero => rw [after_low,put_low_zero,put_low_zero,after_low]
    | succ n => rw [after_succ,put_low_succ,put_low_succ,after_succ]
  · intro n
    rw [after_high,put_high,put_high,after_high]
  · rw [after_tip,put_tip,put_tip,after_tip]

theorem after_split (g : Single F m) :
    constantUnit F m g = after F m g * singleAction F m g := by
  apply Units.ext
  apply LinearMap.ext
  intro x
  rw [Units.val_mul,Module.End.mul_apply,singleAction_val]
  apply full_ext
  · intro n
    cases n with
    | zero => rw [after_low,put_low_zero,const_low]
    | succ n => rw [after_succ,put_low_succ,const_low]
  · intro n
    rw [after_high,put_high,const_high]
  · rw [after_tip,put_tip,const_tip]

#print axioms after_shift
#print axioms after_val
#print axioms after_low
#print axioms after_succ
#print axioms after_high
#print axioms after_tip
#print axioms singleAction_val
#print axioms after_commute
#print axioms after_split

end WeightProof.Pole
