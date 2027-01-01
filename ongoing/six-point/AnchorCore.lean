import AnchorCarrier

/-!
A finite family of possible vertex sets admits a purely combinatorial
test. If an alternating cycle covered by that family is nonzero, a nonempty
subfamily of full size remains in which no codimension-one face is free.
This applies to arbitrary sizes and allows low dimensional degeneracies.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

variable {H : Type} {d : ℕ} {s t : Slat H} {S T : Finset H} {x : Chain H}

def Cover (C : Finset (Finset H)) (x : Chain H) : Prop :=
  ∀ s ∈ x.support, ∃ E ∈ C, entries s ⊆ E

def ClosedFamily (n : ℕ) (C : Finset (Finset H)) : Prop :=
  C.Nonempty ∧ (∀ S ∈ C, S.card = n) ∧ ∀ S ∈ C, ∀ v ∈ S,
    ∃ T ∈ C, T ≠ S ∧ S.erase v ⊆ T

def HasCore (n : ℕ) (C : Finset (Finset H)) : Prop :=
  ∃ D ⊆ C, ClosedFamily n D

private theorem too_small (hx : x ∈ Degree H d) (h : Within S x) (hc : S.card ≤ d) :
    alternate d x = 0 := by
  rw [expand x,map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hl : s.len = d := (Finsupp.mem_supported _ _).mp hx hs
  rw [map_smul,alternate_kill hl ((Finset.card_le_card (h s hs)).trans hc),smul_zero]

theorem must_hit (hd : 0 < d) (hx : x ∈ Degree H d) (he : alternate d x = x) (hne : x ≠ 0)
    (h : Within S x) (hc : S.card ≤ d+1) {v : H} (hv : v ∈ S) :
    ∃ t ∈ (raw x).support, S.erase v ⊆ entries t := by
  have hc' : Within S (cone v x) := by
    intro t ht
    obtain ⟨s,hs,hh⟩ := from_map _ ht
    rw [cone_one] at hh
    rw [from_one hh,entries]
    exact Finset.insert_subset hv (h s hs)
  have he' := alternate_raw (d+1) (cone v x)
  rw [too_small (cone_degree v hx) hc' hc,map_zero,Nat.add_sub_cancel,raw_cone,eps_zero hd hx,
    zero_smul,sub_zero,map_sub,he,eq_comm,sub_eq_zero] at he'
  by_contra! h'
  apply hne
  rw [he',expand (raw x),map_sum,map_sum]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hl : t.len = d-1 := (Finsupp.mem_supported _ _).mp (raw_degree hx) ht
  have hin : insert v (entries t) ⊆ S := Finset.insert_subset hv (within_raw h t ht)
  have hlt : (insert v (entries t)).card < S.card := by
    refine Finset.card_lt_card ⟨hin,fun hback => h' t ht ?_⟩
    intro a ha
    obtain ⟨hn,ha⟩ := Finset.mem_erase.mp ha
    exact (Finset.mem_insert.mp (hback ha)).resolve_left hn
  rw [map_smul,map_smul,cone_one,alternate_kill (show (add v t).len = d by rw [len,hl]; omega)
    (by rw [entries]; omega),smul_zero]

variable {C : Finset (Finset H)}

private theorem assignment (hx : x ∈ Degree H d) (h : Cover C x) :
    ∃ p : Finset H → Chain H, (∑ S ∈ C, p S) = alternate d x ∧
      ∀ S ∈ C, p S ∈ Degree H d ∧ Within S (p S) ∧ alternate d (p S) = p S := by
  choose! f hf hsub using h
  let y (S : Finset H) := x.filter fun s => f s = S
  have hsum : ∑ S ∈ C, y S = x := by
    ext s
    rw [Finsupp.finsetSum_apply]
    by_cases hs : s ∈ x.support
    · rw [Finset.sum_eq_single_of_mem (f s) (hf s hs)]
      · simp [y]
      intro T _ hn
      simp [y,Ne.symm hn]
    rw [Finsupp.notMem_support_iff.mp hs]
    exact Finset.sum_eq_zero fun _ _ => by simp [y,Finsupp.filter_apply,Finsupp.notMem_support_iff.mp hs]
  refine ⟨fun S => alternate d (y S),by rw [← map_sum,hsum],fun S _ => ?_⟩
  have aux (s) (hs : s ∈ (y S).support) : s ∈ x.support ∧ f s = S := by
    unfold y at hs
    rwa [Finsupp.support_filter,Finset.mem_filter] at hs
  have hy : y S ∈ Degree H d := (Finsupp.mem_supported _ _).mpr
    fun _ hs => (Finsupp.mem_supported _ _).mp hx (aux _ hs).1
  refine ⟨(alternate_degree hy).1,alternate_within hy ?_,idempotent hy⟩
  intro s hs
  obtain ⟨hs',hh⟩ := aux s hs
  rw [← hh]
  exact hsub s hs'

theorem core_cover (hd : 0 < d) (hx : x ∈ Degree H d) (hr : raw x = 0)
    (h : Cover C x) (hc : ∀ S ∈ C, S.card ≤ d+1) (hne : alternate d x ≠ 0) :
    ∃ D ⊆ C, Cover D (alternate d x) ∧ ClosedFamily (d+1) D := by
  obtain ⟨p,hp,hp'⟩ := assignment hx h
  let D := C.filter fun S => p S ≠ 0
  have hD (S) (hs : S ∈ D) := Finset.mem_filter.mp hs
  refine ⟨D,Finset.filter_subset _ _,?_,?_,?_,?_⟩
  · intro s hs
    rw [← hp] at hs
    obtain ⟨S,hS,hh⟩ := from_sum hs
    have ne : p S ≠ 0 := fun he => by simp [he] at hh
    exact ⟨_,Finset.mem_filter.mpr ⟨hS,ne⟩,(hp' _ hS).2.1 s hh⟩
  · by_contra h'
    exact hne (hp.symm.trans (Finset.sum_eq_zero fun S hs => by
      by_contra hn
      exact h' ⟨_,Finset.mem_filter.mpr ⟨hs,hn⟩⟩))
  · intro S hs
    obtain ⟨hs',hn⟩ := hD S hs
    obtain ⟨hy,hw,he⟩ := hp' S hs'
    apply le_antisymm (hc S hs')
    by_contra! h'
    exact hn (he.symm.trans (too_small hy hw (by omega)))
  intro S hs v hv
  obtain ⟨hs',hn⟩ := hD S hs
  obtain ⟨hy,hw,he⟩ := hp' S hs'
  obtain ⟨t,ht,ht'⟩ := must_hit hd hy he hn hw (hc S hs') hv
  have h0 : ∑ T ∈ C, raw (p T) = 0 := by
    rw [← map_sum,hp,alternate_raw,hr,map_zero]
  rw [← Finset.add_sum_erase _ _ hs',add_eq_zero_iff_eq_neg] at h0
  rw [h0,Finsupp.support_neg] at ht
  obtain ⟨T,htm,hraw⟩ := from_sum ht
  obtain ⟨hts,htc⟩ := Finset.mem_erase.mp htm
  have hn' : p T ≠ 0 := fun hzero => by simp [hzero] at hraw
  exact ⟨T,Finset.mem_filter.mpr ⟨htc,hn'⟩,hts,
    ht'.trans (within_raw (hp' T htc).2.1 _ hraw)⟩

theorem core_of_cycle (hd : 0 < d) (hx : x ∈ Degree H d) (hr : raw x = 0)
    (h : Cover C x) (hc : ∀ S ∈ C, S.card ≤ d+1) (hne : alternate d x ≠ 0) :
    HasCore (d+1) C := by
  obtain ⟨D,hD,_,hh⟩ := core_cover hd hx hr h hc hne
  exact ⟨D,hD,hh⟩

theorem core_size {n : ℕ} (h : HasCore n C) : n+1 ≤ C.card := by
  obtain ⟨D,hD,⟨S,hS⟩,hs,hn⟩ := h
  choose! f hf hf' hf'' using hn S hS
  have hi : Set.InjOn f (↑S : Set H) := by
    intro v hv w hw he
    by_contra hne
    have hsub : S ⊆ f v := by
      intro a ha
      by_cases h : a = v
      · rw [he]
        exact hf'' w hw (Finset.mem_erase.mpr ⟨h.trans_ne hne,ha⟩)
      exact hf'' v hv (Finset.mem_erase.mpr ⟨h,ha⟩)
    exact hf' v hv (Finset.eq_of_subset_of_card_le hsub (by rw [hs S hS,hs _ (hf v hv)])).symm
  have hsub : S.image f ⊆ D.erase S := by
    intro T ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_erase.mpr ⟨hf' v hv,hf v hv⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hi,hs S hS,Finset.card_erase_of_mem hS] at hcard
  have := Finset.card_pos.mpr (show D.Nonempty from ⟨S,hS⟩)
  have := Finset.card_le_card hD
  omega

#print axioms must_hit
#print axioms core_cover
#print axioms core_of_cycle
#print axioms core_size

end WeightProof.Anchor
