import ConfigComparison
import PolarWedge
import PolarTensor

/-!
Tensor and alternating square take a signed basis to a signed basis.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.ConfigK

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open PolyRep

theorem mark_tensor {a : Single F n} (h : Mark a) : Mark ((tensor n).gl F a) := by
  intro i
  obtain ⟨i,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j,c,hc,hj⟩ := h i.1
  obtain ⟨k,b,hb,hk⟩ := h i.2
  refine ⟨finProdFinEquiv (j,k),c*b,signed_product hc hb,fun t => ?_⟩
  obtain ⟨t,rfl⟩ := finProdFinEquiv.surjective t
  change (tensor n).run a.val _ _ = _
  rw [tensor_entry,hj,hk]
  simp only [Equiv.apply_eq_iff_eq,Prod.ext_iff]
  split_ifs <;> first | simp; done | tauto

theorem signed_row {a : Single F n} {i j : Fin n} {c : F}
    (h : ∀ t, a.val i t = if j = t then c else 0) (t : Fin n) :
    c * (a⁻¹).val j t = if i = t then 1 else 0 := by
  have he : (a.val * (a⁻¹).val) i t = (1 : Matrix (Fin n) (Fin n) F) i t := by
    rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
  simpa [Matrix.mul_apply,h,ite_mul,Matrix.one_apply] using he

theorem mark_wedge {a : Single F n} (h : Mark a) : Mark ((wedge n).gl F a) := by
  intro i
  obtain ⟨i,rfl⟩ := (wedgeEquiv n).surjective i
  obtain ⟨j,c,hc,hj⟩ := h i.val.1
  obtain ⟨k,b,hb,hk⟩ := h i.val.2
  have hn : j ≠ k := by
    rintro rfl
    have hu := signed_row hj i.val.1
    have hv := signed_row hk i.val.1
    simp only [↓reduceIte] at hu
    simp only [(ne_of_lt i.prop).symm,↓reduceIte] at hv
    have hb' : b ≠ 0 := by rcases hb with rfl|rfl <;> simp
    rw [(mul_eq_zero.mp hv).resolve_left hb',mul_zero] at hu
    exact zero_ne_one hu
  rcases hn.lt_or_gt with hjk|hkj
  · refine ⟨wedgeEquiv n ⟨(j,k),hjk⟩,c*b,signed_product hc hb,fun t => ?_⟩
    obtain ⟨t,rfl⟩ := (wedgeEquiv n).surjective t
    change (wedge n).run a.val _ _ = _
    rw [wedge_entry,hj,hk,hj,hk]
    simp only [Equiv.apply_eq_iff_eq,Subtype.ext_iff,Prod.ext_iff]
    have hm : ¬ (j = t.val.2 ∧ k = t.val.1) :=
      fun hm => (not_lt.mpr hjk.le) (hm.1.symm ▸ hm.2.symm ▸ t.prop)
    split_ifs <;> first | simp; done | tauto
  · have hs : -(c*b) = 1 ∨ -(c*b) = -1 := by
      rcases signed_product hc hb with ht|ht <;> simp [ht]
    refine ⟨wedgeEquiv n ⟨(k,j),hkj⟩,-(c*b),hs,fun t => ?_⟩
    obtain ⟨t,rfl⟩ := (wedgeEquiv n).surjective t
    change (wedge n).run a.val _ _ = _
    rw [wedge_entry,hj,hk,hj,hk]
    simp only [Equiv.apply_eq_iff_eq,Subtype.ext_iff,Prod.ext_iff]
    have hm : ¬ (j = t.val.1 ∧ k = t.val.2) :=
      fun hm => (not_lt.mpr hkj.le) (hm.1.symm ▸ hm.2.symm ▸ t.prop)
    split_ifs <;> first | simp; done | tauto

#print axioms mark_tensor
#print axioms signed_row
#print axioms mark_wedge

end WeightProof.ConfigK
