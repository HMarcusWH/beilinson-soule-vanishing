import FrameFixers

/-!
Conjugation supported on the fixed block acts trivially on stabilizer
homology. The argument works in characteristic two as well.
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

variable (F : Type) [Field F] [Algebra F R]

include F in
theorem clear_id (h : Fixing K e) (q : ℕ) : fwd q (clear h) = LinearMap.id := by
  have hi : fwd q (MonoidHom.id K) = LinearMap.id := LinearMap.ext fwd_id
  rw [← hi]
  by_cases h2 : (2 : F) = 0
  · exact shear_fwd (off_comm K e) (off_normal h) (off_diff h) 1
      (by intro a;simp) (.inr (fun a =>
        Subtype.ext (Subtype.ext (congrArg (fun z : shear e => z.val) (twice_off F h2 (unwrap a)))))) q
  obtain ⟨b,hb⟩ := doubles F h.idem h2
  have hm : b ∈ K := by
    rw [h.mem,hb,mul_add,mul_one,sub_mul 1 e e,one_mul,h.idem,sub_self,add_zero]
  let u : K := ⟨b,hm⟩
  exact shear_fwd (off_comm K e) (off_normal h) (off_diff h) u⁻¹
    (fun a => Subtype.ext (doubles_central hb (fixed_preserves h) a))
    (.inl (fun a => Subtype.ext (doubles_action hb (unwrap a)))) q

theorem clear_conj (h : Fixing K e) {t : Rˣ} (hr : t.val*e = e)
    {σ : K →* K} (ha : Acts t σ) :
    (clear h).comp σ = clear h := by
  refine MonoidHom.ext fun a => Subtype.ext (Units.ext ?_)
  change (eraseRep (fixed_preserves h) (σ a)).val =
    (eraseRep (fixed_preserves h) a).val
  have hi : (t⁻¹).val * e = e := by
    calc
      _ = (t⁻¹).val * (t.val*e) := congrArg _ hr.symm
      _ = e := by rw [← mul_assoc,Units.inv_mul,one_mul]
  rw [fixed_erase h,fixed_erase h,← ha,Units.val_mul,Units.val_mul,mul_assoc,hr,mul_assoc]
  have hh : (t⁻¹).val * (a.val.val*e) = a.val.val*e := by
    calc
      _ = (t⁻¹).val * (e*(a.val.val*e)) := congrArg _ (fixed_part h a).symm
      _ = _ := by rw [← mul_assoc,hi,fixed_part h]
  rw [hh]

include F in
theorem fixed_action (h : Fixing K e) {t : Rˣ} (hr : t.val*e = e)
    {σ : K →* K} (ha : Acts t σ) (q : ℕ) : fwd q σ = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  have hh := fwd_fwd (clear h) σ x
  rw [clear_conj h hr ha,clear_id F h q] at hh
  exact hh

#print axioms clear_id
#print axioms clear_conj
#print axioms fixed_action

end WeightProof.Frame
