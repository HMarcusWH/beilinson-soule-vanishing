import AnchorRidges

/-!
Below twice the facet size the entire closed family is supported on
one more vertex than a single facet.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

variable {H : Type} {d : ℕ} {S T B : Finset H} {C : Finset (Finset H)}

theorem vertex_degree (h : ClosedFamily d C) (hS : S ∈ C) {x : H} (hx : x ∈ S) :
    d ≤ (C.filter fun T => x ∈ T).card := by
  let V := C.filter fun T => x ∈ T
  choose! f hf hn hs using h.2.2 _ hS
  have inj : Set.InjOn f (↑(S.erase x) : Set H) := by
    intro v hv w hw he
    have hv' := Finset.mem_of_mem_erase hv
    have hw' := Finset.mem_of_mem_erase hw
    by_contra hne
    have sub : S ⊆ f v := by
      intro a ha
      by_cases e : a = v
      · rw [he]
        exact hs w hw' (Finset.mem_erase.mpr ⟨e.trans_ne hne,ha⟩)
      exact hs v hv' (Finset.mem_erase.mpr ⟨e,ha⟩)
    exact hn v hv' (Finset.eq_of_subset_of_card_le sub (by rw [h.2.1 S hS,h.2.1 _ (hf v hv')])).symm
  have sub : (S.erase x).image f ⊆ V.erase S := by
    intro T ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_erase.mpr ⟨hn _ hv,Finset.mem_filter.mpr
      ⟨hf _ hv,hs v hv (Finset.mem_erase.mpr ⟨hne.symm,hx⟩)⟩⟩
  have hcard := Finset.card_le_card sub
  have hm : S ∈ V := Finset.mem_filter.mpr ⟨hS,hx⟩
  have := Finset.card_pos.mpr (show V.Nonempty from ⟨S,hm⟩)
  rw [Finset.card_image_of_injOn inj,Finset.card_erase_of_mem hx,h.2.1 _ hS,
    Finset.card_erase_of_mem hm] at hcard
  change d ≤ V.card
  omega

theorem adjacent (hd : 1 ≤ d) (h : ClosedFamily d C) :
    ∃ B, B.card = d+1 ∧ 2 ≤ (omissions C B).card := by
  obtain ⟨S,hs⟩ := h.1
  have hsize := h.2.1 S hs
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (hd.trans hsize.ge)
  obtain ⟨T,ht,hn,hh⟩ := h.2.2 _ hs _ hv
  have ht' := h.2.1 T ht
  have hns : ¬ T ⊆ S := fun hsub =>
    hn (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨w,hw,hw'⟩ := Finset.not_subset.mp hns
  let B := insert w S
  have hb : B.card = d+1 := by rw [show B = insert w S from rfl,Finset.card_insert_of_notMem hw',hsize]
  have hwv : w ≠ v := fun e => hw' (e ▸ hv)
  have he : B.erase v = T := by
    refine Finset.eq_of_subset_of_card_le ?_ (by
      rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hv : v ∈ B),hb,ht']; omega)
    intro x hx
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hw
    exact hh (Finset.mem_erase.mpr ⟨hne,hx⟩)
  have ho : v ∈ omissions C B :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hv,he.symm ▸ ht⟩
  have ho' : w ∈ omissions C B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,?_⟩
    rwa [show B = insert w S from rfl,Finset.erase_insert hw']
  have hp := Finset.card_le_card (show ({w,v} : Finset H) ⊆ omissions C B by
    exact Finset.insert_subset ho' (Finset.singleton_subset_iff.mpr ho))
  rw [Finset.card_pair hwv] at hp
  exact ⟨B,hb,hp⟩

theorem small_closed (hd : 1 ≤ d) (h : ClosedFamily d C) (hs : C.card < 2*d) :
    ∃ B, B.card = d+1 ∧ ∀ T ∈ C, T ⊆ B := by
  obtain ⟨B,hb,hk⟩ := adjacent hd h
  have he := all_omissions h hs hb hk
  have ht := omission_total C B
  refine ⟨B,hb,fun T hT => ?_⟩
  by_contra hne
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp hne
  have sub : (C.filter fun S => x ∈ S) ⊆ exteriorSets C B := by
    intro S hm
    obtain ⟨hS,hxS⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hS,fun h => hx' (h hxS)⟩
  have := (vertex_degree h hT hx).trans (Finset.card_le_card sub)
  omega

theorem short_cycle (hd : 0 < d) {x : Chain H} (hx : x ∈ Degree H d)
    (he : alternate d x = x) (hr : raw x = 0)
    (h : Cover C x) (hc : ∀ S ∈ C, S.card ≤ d+1) (hs : C.card < 2*(d+1)) (hne : x ≠ 0) :
    ∃ B, B.card = d+2 ∧ Within B x := by
  obtain ⟨D,hD,ha,hh⟩ := core_cover hd hx hr h hc (he.symm ▸ hne)
  obtain ⟨B,hb,ht⟩ := small_closed (by omega) hh ((Finset.card_le_card hD).trans_lt hs)
  rw [he] at ha
  refine ⟨B,hb,fun s hs => ?_⟩
  obtain ⟨S,hS,hsub⟩ := ha s hs
  exact hsub.trans (ht S hS)

#print axioms vertex_degree
#print axioms adjacent
#print axioms small_closed
#print axioms short_cycle

end WeightProof.Anchor
