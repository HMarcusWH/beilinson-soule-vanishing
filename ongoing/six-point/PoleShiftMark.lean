import PoleDivision

/-!
The two opposite scalar factors lift to the balanced shift.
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


theorem left_entry (i : Fin m) (k : Tags m) :
    entry (shiftUnit F m).val (lo i) k =
      (if lo i=k then left F X else 0) + (if hi i=k then front F else 0) := by
  apply LinearMap.ext
  intro p
  rw [entry_apply,LinearMap.add_apply]
  change upwards F m (ins F k p) _ = _
  rw [up_lo,raise,ins_apply,ins_apply]
  by_cases h : lo i=k <;> by_cases e : hi i=k <;>
    simp [h,e,front_apply]

theorem right_entry (i : Fin m) (k : Tags m) :
    entry (shiftUnit F m).val (hi i) k = if hi i=k then dropX F else 0 := by
  apply LinearMap.ext
  intro p
  rw [entry_apply]
  change upwards F m (ins F k p) _ = _
  rw [up_hi,ins_apply]
  by_cases h : hi i=k <;> simp [h,dropX]

theorem tip_entry (k : Tags m) :
    entry (shiftUnit F m).val (tip m) k = if tip m=k then 1 else 0 := by
  apply LinearMap.ext
  intro p
  rw [entry_apply]
  change ins F k p (tip m) = _
  rw [ins_apply]
  split <;> rfl

theorem left_price (a : (Kt F)ˣ) (i : Fin m) (k : Tags m) :
    correct (tandem F m (a,1)) (lo i) k = if lo i=k then a.val else 0 := by
  revert k
  apply tags_cases
  · intro j
    simp only [lo_lo]
    simp [correct,tandem,lo,join_LL,tandem_left,
      Matrix.scalar_apply,Matrix.diagonal_apply]
  · intro j
    rw [ite_eq_right (lo_hi i j)]
    simp [-Fin.natAdd_eq_addNat,correct,tandem,lo,hi,join_LR]
  · simp [correct,lo,tip]

theorem right_price (a : (Kt F)ˣ) (i : Fin m) (k : Tags m) :
    correct (tandem F m (a,1)) (hi i) k = if hi i=k then (a⁻¹).val else 0 := by
  revert k
  apply tags_cases
  · intro j
    rw [ite_eq_right (Ne.symm (lo_hi j i))]
    simp [-Fin.natAdd_eq_addNat,correct,tandem,lo,hi,join_RL]
  · intro j
    simp only [hi_hi]
    simp [-Fin.natAdd_eq_addNat,correct,tandem,hi,join_RR,tandem_right,-map_inv,
      Matrix.scalar_apply,Matrix.diagonal_apply]
  · simp [correct,hi,tip]

theorem tip_price (a : (Kt F)ˣ) (k : Tags m) :
    correct (tandem F m (a,1)) (tip m) k = if tip m=k then 1 else 0 := by
  revert k
  apply tags_cases
  · intro i
    simp [tip,correct,lo]
  · intro i
    simp [tip,correct,hi]
  · simp [tip,correct,tandem_det]

theorem shift_mark :
    Mark (correct (tandem F m (time F,1))) (shiftUnit F m).val := by
  apply tags_cases
  · intro i k
    rw [left_entry,left_price]
    have h := rep_add (rep_indicator rep_time (lo i=k)) (rep_indicator (rep_front (F:=F)) (hi i=k))
    simpa only [ite_self,add_zero] using h
  · intro i k
    rw [right_entry,right_price]
    exact rep_indicator rep_dropX _
  · intro k
    rw [tip_entry,tip_price]
    exact rep_indicator rep_one _

#print axioms left_entry
#print axioms right_entry
#print axioms tip_entry
#print axioms left_price
#print axioms right_price
#print axioms tip_price
#print axioms shift_mark

end WeightProof.Pole
