import CofactorReach

/-!
The number of discarded colours is strictly smaller than the index, with a choice of lifts in a common intersection.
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

theorem can_reach [L.FiniteIndex] {T : Finset (Fin d)} (h : Subgroup.closure (moves U) = ⊤)
    (ht : T.card < (reach U L T).ncard) :
    ∃ B, reach U L B = Set.univ ∧ B.card < Nat.card (G ⧸ L) := by
  by_cases hh : reach U L T = Set.univ
  · exact ⟨T,hh,ht.trans_le (Set.ncard_le_card _)⟩
  obtain ⟨i,hi⟩ := grow h hh
  have he := Set.ncard_lt_ncard hi
  have hk := Finset.card_insert_le i T
  have hn := Set.ncard_le_card (reach U L (insert i T))
  exact can_reach (T := insert i T) h (by omega)
termination_by Nat.card (G ⧸ L) - (reach U L T).ncard
decreasing_by omega

theorem reach_index (U : Fin d → Subgroup G) (L : Subgroup G) [L.FiniteIndex]
    (h : Subgroup.closure (moves U) = ⊤) :
    ∃ B, reach U L B = Set.univ ∧ B.card < Nat.card (G ⧸ L) :=
  can_reach (T := ∅) h ((Set.ncard_pos (Set.toFinite _)).mpr ⟨_,1,Subgroup.one_mem _,rfl⟩)

theorem enough (ht : reach U L T = Set.univ) (h : m + T.card < d) :
    ∃ e : Fin (m+1) ↪ Fin d, Across U e L := by
  have hh : Fintype.card (Fin (m+1)) ≤ Fintype.card (Tᶜ : Finset (Fin d)) := by
    rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hh
  refine ⟨e.trans (Function.Embedding.subtype _),fun x => ?_⟩
  have hx : QuotientGroup.mk x ∈ reach U L T := by rw [ht]; trivial
  obtain ⟨r,hr,he⟩ := hx
  exact ⟨r,fun j => hr _ (Finset.mem_compl.mp (e j).prop),QuotientGroup.eq.mp he⟩

theorem faces_index (h : Faces G d) (L : Subgroup G) [L.FiniteIndex]
    (hm : m + Nat.card (G ⧸ L) ≤ d) : Faces L (m+1) := by
  obtain ⟨U,hu,hc⟩ := h
  obtain ⟨T,ht,he⟩ := reach_index U L hc
  obtain ⟨_,hh⟩ := enough (m := m) ht (by omega)
  exact faces_across hu hc hh

#print axioms can_reach
#print axioms reach_index
#print axioms enough
#print axioms faces_index

end WeightProof.Cofactor
