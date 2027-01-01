import CofactorIndex

/-!
Normal quotients double the reachable order at each strict increase. The loss of colours is at most logarithmic.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Cofactor

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


variable {U : Fin d → Subgroup G} {L : Subgroup G} {T : Finset (Fin d)}

variable [L.FiniteIndex] [L.Normal]

omit [L.FiniteIndex] in
theorem reach_card : (reach U L T).ncard =
    Nat.card ((common U T).map (QuotientGroup.mk' L)) := by
  rw [← Nat.card_coe_set_eq]
  rfl

theorem doubles (i : Fin d) (hi : reach U L T ⊂ reach U L (insert i T)) :
    (reach U L T).ncard * 2 ≤ (reach U L (insert i T)).ncard := by
  have he := Set.ncard_lt_ncard hi
  have hv : (reach U L T).ncard ∣ (reach U L (insert i T)).ncard := by
    rw [reach_card,reach_card]
    exact Subgroup.card_dvd_of_le (Subgroup.map_mono (wider i))
  obtain ⟨k,hk⟩ := hv
  rw [hk] at he ⊢
  have hh : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at he
  exact Nat.mul_le_mul_left _ hh

theorem exponential (h : Subgroup.closure (moves U) = ⊤) {T : Finset (Fin d)}
    (ht : 2^T.card ≤ (reach U L T).ncard) :
    ∃ B, reach U L B = Set.univ ∧ 2^B.card ≤ Nat.card (G ⧸ L) := by
  by_cases hh : reach U L T = Set.univ
  · exact ⟨T,hh,ht.trans (Set.ncard_le_card _)⟩
  obtain ⟨i,hi⟩ := grow h hh
  have he := Set.ncard_lt_ncard hi
  have hn := Set.ncard_le_card (reach U L (insert i T))
  have hk : 2^(insert i T).card ≤ 2^(T.card+1) :=
    Nat.pow_le_pow_right (by decide) (Finset.card_insert_le i T)
  rw [pow_succ] at hk
  exact exponential (T := insert i T) h (hk.trans
    ((Nat.mul_le_mul_right _ ht).trans (doubles i hi)))
termination_by Nat.card (G ⧸ L) - (reach U L T).ncard
decreasing_by omega

theorem faces_normal (h : Faces G d) (L : Subgroup G) [L.FiniteIndex] [L.Normal]
    (hm : Nat.card (G ⧸ L) < 2^(d-m)) : Faces L (m+1) := by
  obtain ⟨U,hu,hc⟩ := h
  have ht : 2^(∅ : Finset (Fin d)).card ≤ (reach U L ∅).ncard := by
    rw [Finset.card_empty,pow_zero]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,1,Subgroup.one_mem _,rfl⟩
  obtain ⟨T,hT,he⟩ := exponential hc ht
  have hs : T.card < d-m := by
    by_contra! hh
    exact hm.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans he)
  obtain ⟨_,hh⟩ := enough (m := m) hT (by omega)
  exact faces_across hu hc hh

#print axioms reach_card
#print axioms doubles
#print axioms exponential
#print axioms faces_normal

end WeightProof.Cofactor
