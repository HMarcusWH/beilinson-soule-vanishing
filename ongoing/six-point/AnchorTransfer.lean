import AnchorTransport
import Mathlib.GroupTheory.Index

/-!
Rational homology of any group comes from every finite-index subgroup.
Sum the right translates by representatives of H/K. Translating an input
permutes the summands modulo right K-translations.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

open WeightProof.Modular

variable {G H : Type} [Group G] [Group H] {d : ℕ} {φ : G →* H}

variable {K : Subgroup H} {x : Chain H}

def transfer (K : Subgroup H) [Fintype (H ⧸ K)] : Chain H →ₗ[ℚ] Chain H :=
  ∑ q : H ⧸ K, shift q.out

theorem transfer_apply (K : Subgroup H) [Fintype (H ⧸ K)] (x : Chain H) :
    transfer K x = ∑ q : H ⧸ K, shift q.out x := by rw [transfer,LinearMap.sum_apply]

theorem transfer_shift (K : Subgroup H) [Fintype (H ⧸ K)] (g : H) (x : Chain H) :
    transfer K (shift g x) - transfer K x ∈ rel (K : Set H) := by
  let f (q : H ⧸ K) := shift q.out x
  have he : (∑ q : H ⧸ K, f (g • q)) = ∑ q : H ⧸ K, f q :=
    Equiv.sum_comp (MulAction.toPerm g) f
  rw [transfer_apply,transfer_apply,← he,← Finset.sum_sub_distrib]
  refine (rel _).sum_mem fun q _ => ?_
  have hk : (g • q).out⁻¹ * (g*q.out) ∈ K := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul,MulAction.Quotient.mk_smul_out]
  have h := difference hk (f (g • q))
  unfold f at h
  rw [← shift_mul,mul_inv_cancel_left,shift_mul] at h
  exact h

theorem transfer_normalize (K : Subgroup H) [Fintype (H ⧸ K)] (x : Chain H) :
    transfer K (N x) - transfer K x ∈ rel (K : Set H) := by
  rw [expand x]
  simp only [map_sum,map_smul,← Finset.sum_sub_distrib,← smul_sub]
  refine (rel _).sum_mem fun s _ => (rel _).smul_mem _ ?_
  rw [N_one,core,tag,← send_one]
  exact transfer_shift K _ _

theorem transfer_origin (K : Subgroup H) [K.FiniteIndex] (hx : x ∈ Cycle H d) :
    ComesFrom K d x (Nat.card (H ⧸ K) * x.support.card) := by
  let _ := Fintype.ofFinite (H ⧸ K)
  let c : ℚ := Fintype.card (H ⧸ K)
  have hc : c ≠ 0 := by unfold c;exact_mod_cast (Fintype.card_pos (α := H ⧸ K)).ne'
  let y := c⁻¹ • transfer K x
  have hm : y ∈ Degree H d := by
    unfold y
    rw [transfer_apply]
    exact (Degree H d).smul_mem _ ((Degree H d).sum_mem fun q _ =>
      send_degree _ (graded_le hx.1))
  have he : N y = x := by
    unfold y
    rw [map_smul,transfer_apply,map_sum]
    simp only [shift,N_send,N_eq hx.1,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℚ]
    exact inv_smul_smul₀ hc _
  have hr : raw y ∈ rel (K : Set H) := by
    have hh := transfer_normalize K (raw x)
    rw [← bd_eq,show bd x = 0 from hx.2,map_zero,zero_sub] at hh
    unfold y
    rw [map_smul]
    refine (rel _).smul_mem _ ?_
    have ht : raw (transfer K x) = transfer K (raw x) := by
      rw [transfer_apply,transfer_apply,map_sum]
      exact Finset.sum_congr rfl fun q _ => raw_send _ _
    rw [ht]
    exact (rel _).neg_mem_iff.mp hh
  have hb : y.support.card ≤ Nat.card (H ⧸ K) * x.support.card := by
    unfold y
    rw [transfer_apply,Nat.card_eq_fintype_card,← Finset.card_univ]
    exact (Finset.card_le_card Finsupp.support_smul).trans (sum_bound _ _ _
      fun q _ => map_bound (Slat.map (· * q.out)) _)
  have h := from_subgroup hm hr
  rw [he] at h
  obtain ⟨z,hz,eq,sz⟩ := h
  exact ⟨z,hz,eq,sz.trans hb⟩

#print axioms transfer_apply
#print axioms transfer_shift
#print axioms transfer_normalize
#print axioms transfer_origin

end WeightProof.Anchor
