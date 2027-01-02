import ShearExtend
import WeightProof.Shear

/-! Passing from an extension to its associated blocks using an idempotent. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Shear

open WeightProof.Modular WeightProof.Anchor

variable {R : Type} [Ring R] {e x y : R} {G : Type} [Group G] {d : ℕ}

theorem shear_decompose (e : R) (a : Rˣ) (ha : a ∈ shear e) :
    ∃ x, Off e x ∧ a.val = 1+x :=
  ⟨diff a,ha,by unfold diff;abel⟩

theorem shear_comm (e : R) (a b : shear e) : a*b = b*a := by
  apply Subtype.ext
  apply Units.ext
  have hh : diff (a.val*b.val) = diff (b.val*a.val) := by
    rw [diff_mul (e := e) a.property b.property,diff_mul (e := e) b.property a.property,
      add_comm]
  exact sub_left_inj.mp hh

def part (e x : R) := e*x - x*e

def erase (e x : R) := x - part e x

theorem part_mul (e x y : R) : part e (x*y) = part e x*y + x*part e y := by
  simp only [part,sub_mul,mul_sub,mul_assoc]
  abel

theorem erase_comm (h : Off e (part e x)) : e*erase e x = erase e x*e := by
  unfold erase
  rw [mul_sub,sub_mul,h.1,h.2,sub_zero,part,sub_sub_cancel]

theorem erase_one (e : R) : erase e 1 = 1 := by simp [erase,part]

theorem erase_mul (hx : Off e (part e x)) (hy : Off e (part e y)) :
    erase e (x*y) = erase e x * erase e y := by
  rw [erase,erase,erase,part_mul,sub_mul,mul_sub,mul_sub,square_zero hx hy]
  abel

def Preserves (e : R) (f : G →* Rˣ) := ∀ a, Off e (part e (f a).val)

def eraseRep {f : G →* Rˣ} (h : Preserves e f) : G →* Rˣ where
  toFun a := ⟨erase e (f a).val,erase e (f a⁻¹).val,by
    rw [← erase_mul (h a) (h a⁻¹),← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one,
      erase_one],by
    rw [← erase_mul (h a⁻¹) (h a),← Units.val_mul,← map_mul,inv_mul_cancel,map_one,Units.val_one,
      erase_one]⟩
  map_one' := Units.ext (by
    change erase e (f 1).val = (1:R)
    rw [map_one,Units.val_one,erase_one])
  map_mul' a b := Units.ext (by
    change erase e (f (a*b)).val = erase e (f a).val * erase e (f b).val
    rw [map_mul,Units.val_mul,erase_mul (h a) (h b)])

theorem erase_val {f : G →* Rˣ} (h : Preserves e f) (a : G) :
    (eraseRep h a).val = erase e (f a).val := rfl

#print axioms shear_decompose
#print axioms shear_comm
#print axioms part_mul
#print axioms erase_comm
#print axioms erase_one
#print axioms erase_mul
#print axioms erase_val

end WeightProof.Shear
