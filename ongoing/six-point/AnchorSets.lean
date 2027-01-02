import Diagonal

/-!
For a right coset containing at least d vertices of a (d+1)-simplex,
there are at most two possible outside vertices. Two different cosets
cannot each contain d distinct vertices when d is at least three.
All vertex counts below are counts of distinct group elements.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

variable {H : Type} [Group H] {d : ℕ} {U : Subgroup H} {s t : Slat H}

def Block (U : Subgroup H) (E : Finset H) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x * y⁻¹ ∈ U

def Inside (U : Subgroup H) (s : Slat H) : Prop :=
  Block U (entries s)

def Large (U : Subgroup H) (k : ℕ) (s : Slat H) : Prop :=
  ∃ E ⊆ entries s, k ≤ E.card ∧ Block U E

def Layer (U : Subgroup H) (d : ℕ) (s : Slat H) : Prop :=
  d+2 ≤ (entries s).card ∧ Large U d s ∧ ¬ Large U (d+1) s

def outside (U : Subgroup H) (k : ℕ) (s : Slat H) : Finset H :=
  (entries s).filter fun o => ∃ E ⊆ entries s, k ≤ E.card ∧ Block U E ∧
    ∀ x ∈ E, x * o⁻¹ ∉ U

theorem block_tag {E : Finset H} (he : Block U E) (g : H) :
    Block U (E.image (· * g)) := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  simpa [mul_inv_rev, ← mul_assoc] using he x hx y hy

theorem inside_tag (U : Subgroup H) (s : Slat H) (g : H) :
    Inside U (s.tag g) ↔ Inside U s := by
  have aux (t : Slat H) (a : H) (h : Inside U t) : Inside U (t.tag a) := by
    unfold Inside tag
    rw [entries_map]
    exact block_tag h a
  refine ⟨fun h => ?_, aux _ _⟩
  simpa only [tag_tag, mul_inv_cancel, tag_one] using aux _ g⁻¹ h

theorem outside_tag {o : H} (h : o ∈ outside U d s) (g : H) :
    o * g ∈ outside U d (s.tag g) := by
  obtain ⟨ho,E,hE,hk,he,hn⟩ := Finset.mem_filter.mp h
  unfold outside tag
  rw [entries_map]
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ho,
    E.image (· * g), Finset.image_mono _ hE, ?_, block_tag he g, ?_⟩
  · rwa [Finset.card_image_of_injective _ (fun _ _ h' => mul_right_cancel h')]
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  simpa [mul_inv_rev, ← mul_assoc] using hn x hx

theorem outside_mono {o : H} {k : ℕ} (ht : entries t ⊆ entries s) (hk : k ≤ d)
    (h : o ∈ outside U d t) : o ∈ outside U k s := by
  obtain ⟨ho,E,hE,hk',he,hn⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨ht ho,E,hE.trans ht,hk.trans hk',he,hn⟩

omit [Group H] in
theorem subset_touch (ht : s.Touches t) : entries t ⊆ entries s :=
  fun _ h => mem_entries.mpr (vertex_up ht (mem_entries.mp h))

/-- The selected vertex is on the outside whenever there is such a vertex.
Choose on the core first, so that the rule commutes with every translation. -/
private def pick (U : Subgroup H) (k : ℕ) (s : Slat H) : H :=
  if h : (outside U k s).Nonempty then h.choose else 1

def point (U : Subgroup H) (k : ℕ) (s : Slat H) : H :=
  pick U k s.core * s.head

theorem point_tag (U : Subgroup H) (k : ℕ) (s : Slat H) (g : H) :
    point U k (s.tag g) = point U k s * g := by
  simp only [point, core_tag, head_tag, mul_assoc]

theorem point_mem (h : (outside U d s).Nonempty) : point U d s ∈ outside U d s := by
  have hc : (outside U d s.core).Nonempty := by
    obtain ⟨o,ho⟩ := h
    exact ⟨_,outside_tag ho s.head⁻¹⟩
  have hp : pick U d s.core ∈ outside U d s.core := by
    rw [pick,dite_eq_left hc]
    exact hc.choose_spec
  simpa only [tag_core,point] using outside_tag hp s.head

private theorem disjoint (hd : 3 ≤ d) (hs : s.len = d+1) {E : Finset H}
    (hE : E ⊆ entries s) (hk : d ≤ E.card) (he : Block U E) :
    outside U d s ⊆ entries s \ E := by
  intro o ho
  obtain ⟨hom,F,hF,hf,hb,hn⟩ := Finset.mem_filter.mp ho
  refine Finset.mem_sdiff.mpr ⟨hom, fun h => ?_⟩
  have hdis : Disjoint E F := Finset.disjoint_left.mpr fun x hx hx' => hn x hx' (he x hx _ h)
  have hc := (Finset.card_le_card (Finset.union_subset hE hF)).trans (entries_le s)
  rw [Finset.card_union_of_disjoint hdis] at hc
  omega

theorem outside_count (hd : 3 ≤ d) (hs : s.len = d+1) :
    (outside U d s).card ≤ 2 ∧ (2 ≤ (outside U d s).card → Layer U d s) := by
  by_cases h : (outside U d s).Nonempty
  · obtain ⟨o,ho⟩ := h
    obtain ⟨_,E,hE,hk,he,_⟩ := Finset.mem_filter.mp ho
    have hc := Finset.card_le_card (disjoint hd hs hE hk he)
    rw [Finset.card_sdiff_of_subset hE] at hc
    have hl := entries_le s
    refine ⟨by omega, fun htwo => ⟨by omega, ⟨E,hE,hk,he⟩, ?_⟩⟩
    rintro ⟨F,hF,hf,hb⟩
    have h' := Finset.card_le_card (disjoint hd hs hF (by omega) hb)
    rw [Finset.card_sdiff_of_subset hF] at h'
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

theorem outside_unique (hd : 3 ≤ d) (hs : s.len = d+1)
    (h : (outside U (d+1) s).Nonempty) : (outside U d s).card ≤ 1 := by
  obtain ⟨o,ho⟩ := h
  obtain ⟨_,E,hE,hk,he,_⟩ := Finset.mem_filter.mp ho
  by_contra! h'
  exact ((outside_count hd hs).2 (by omega)).2.2 ⟨E,hE,hk,he⟩

#print axioms block_tag
#print axioms inside_tag
#print axioms outside_tag
#print axioms outside_mono
#print axioms subset_touch
#print axioms point_tag
#print axioms point_mem
#print axioms outside_count
#print axioms outside_unique

end WeightProof.Anchor
