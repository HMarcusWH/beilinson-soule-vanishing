import ShearBlock

/-!
A subgroup fixing the rows selected by 1 - e admits a projection
discarding the shear. Keep the codomain inside the subgroup.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open WeightProof.Shear

variable {R : Type} [Ring R] {e : R} {K : Subgroup Rˣ}

structure Fixing (K : Subgroup Rˣ) (e : R) : Prop where
  idem : e*e = e
  mem : ∀ a : Rˣ, a ∈ K ↔ (1-e)*a.val = 1-e

theorem fixed_mul (h : Fixing K e) (a : K) :
    e*a.val.val = a.val.val - 1 + e := by
  have hh := (h.mem _).mp a.prop
  rw [sub_mul,one_mul] at hh
  rw [← sub_sub_cancel a.val.val (e*a.val.val),hh]
  abel

theorem fixed_part (h : Fixing K e) (a : K) :
    e*(a.val.val*e) = a.val.val*e := by
  rw [← mul_assoc,fixed_mul h,add_mul,sub_mul,one_mul,h.idem,sub_add_cancel]

theorem fixed_preserves (h : Fixing K e) : Preserves e K.subtype := by
  intro a
  change Off e (part e a.val.val)
  constructor
  · rw [part,mul_sub,fixed_part h,← mul_assoc,h.idem]
  rw [part,sub_mul,mul_assoc,mul_assoc,h.idem,fixed_part h,sub_self]

theorem fixed_erase (h : Fixing K e) (a : K) :
    (eraseRep (fixed_preserves h) a).val = (1-e) + a.val.val*e := by
  change a.val.val - (e*a.val.val - a.val.val*e) = _
  rw [fixed_mul h]
  abel

theorem fixed_mem (h : Fixing K e) (a : K) : eraseRep (fixed_preserves h) a ∈ K := by
  rw [h.mem,fixed_erase h,mul_add,mul_sub (1-e),mul_one,
    sub_mul 1 e e,one_mul,h.idem,sub_self,sub_zero,sub_mul,one_mul,fixed_part h,sub_self,add_zero]

def clear (h : Fixing K e) : K →* K :=
  (eraseRep (fixed_preserves h)).codRestrict K (fixed_mem h)

def offGroup (K : Subgroup Rˣ) (e : R) := (shear e).comap K.subtype

def unwrap (a : offGroup K e) : shear e := ⟨a.val.val,a.property⟩

theorem off_comm (K : Subgroup Rˣ) (e : R) (a b : offGroup K e) : a*b = b*a :=
  Subtype.ext (Subtype.ext (congrArg (fun z : shear e => z.val) (shear_comm e (unwrap a) (unwrap b))))

theorem off_normal (h : Fixing K e) : Normalizes (clear h) (offGroup K e) :=
  fun a b hb => erase_normalizes (fixed_preserves h) a b.val hb

theorem off_diff (h : Fixing K e) (a : K) : (clear h a)⁻¹ * a ∈ offGroup K e :=
  erase_diff (fixed_preserves h) a

#print axioms fixed_mul
#print axioms fixed_part
#print axioms fixed_preserves
#print axioms fixed_erase
#print axioms fixed_mem
#print axioms off_comm
#print axioms off_normal
#print axioms off_diff

end WeightProof.Frame
