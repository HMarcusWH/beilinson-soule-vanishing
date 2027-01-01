import AnchorTop

/-!
For clean witnesses the upper two layers carry separate contributions.
All lower maxima forced by the seam argument are additional positions.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

open WeightProof.SubgroupLayers

variable {G H : Type} [Group G] [Group H] {d k : ℕ} {L J : G →* H}
  {p q : ℚ} {z : Chain G} {b : Chain H} {U : Subgroup H}

def exteriorMinimum (d : ℕ) := d-2 + d + targetCount d

theorem clean_count (hd : 4 ≤ d) (hp : Required U d b)
    (ht : targetCount d ≤ (top U d b).card)
    (h : ∀ k, 2 ≤ k → k ≤ d+1 → Wide d (seam U k b)) :
    exteriorMinimum d ≤ b.support.card := by
  let V := b.support.filter (Layer U d)
  let W := top U d b
  let T := b.support \ (V ∪ W)
  have dis : Disjoint V W := Finset.disjoint_left.mpr fun _ hv hw =>
    (Finset.mem_filter.mp hv).2.2.2 (Finset.mem_filter.mp hw).2.1
  have pick (i : Fin (d-2)) :
      ∃ s : ↥T, high U (i.val+2) s.val ∧ ¬ high U (i.val+3) s.val := by
    obtain ⟨t,htt,_⟩ := (h (i.val+2) (by omega) (by omega)).2.2
    obtain ⟨_,_,s,hs,hh,hn,_⟩ := location htt
    refine ⟨⟨s,Finset.mem_sdiff.mpr ⟨hs,?_⟩⟩,hh,hn⟩
    intro hv
    rcases Finset.mem_union.mp hv with hv | hw
    · obtain ⟨E,hE,hk,he⟩ := (Finset.mem_filter.mp hv).2.2.1
      exact hn ⟨E,hE,by omega,he⟩
    obtain ⟨E,hE,hk,he⟩ := (Finset.mem_filter.mp hw).2.1
    exact hn ⟨E,hE,by omega,he⟩
  choose g hg using pick
  have aux (i j : Fin (d-2)) (he : g i = g j) : i.val ≤ j.val := by
    by_contra! hgt
    obtain ⟨E,hE,hk,hs⟩ := (hg i).1
    rw [he] at hE
    exact (hg j).2 ⟨E,hE,by omega,hs⟩
  have inj : Function.Injective g := fun i j he => Fin.ext (le_antisymm (aux i j he) (aux j i he.symm))
  have hcard := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin,Fintype.card_coe] at hcard
  have hsub : V ∪ W ⊆ b.support := Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hle := Finset.card_le_card hsub
  unfold T at hcard
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint dis] at hcard
  rw [Finset.card_union_of_disjoint dis] at hle
  have hv : d ≤ V.card := hp.multiplicity
  change targetCount d ≤ W.card at ht
  unfold exteriorMinimum
  omega

theorem clean_exterior (hd : 4 ≤ d) (hq : q ≠ 0) (hz : z ∈ Cycle G d) (hb : b ∈ Graded H (d+1))
    (eb : bd b = p • push L z - q • push J z) (hs : Separates U L J z)
    (hf : ∀ s ∈ b.support, d+1 < (entries s).card)
    (hf' : ∀ s ∈ z.support, d < (entries (s.map L)).card)
    (h : ∀ k, 2 ≤ k → k ≤ d+1 → Wide d (seam U k b))
    (hn : push J z ∉ Boundary H d) :
    Required U d b ∧ targetCount d ≤ (top U d b).card ∧ exteriorMinimum d ≤ b.support.card := by
  have hp := exterior (by omega) hq hz hb eb hs hn
  have ht := top_lower hd hq hz hb eb hs hf hf' hn
  exact ⟨hp,ht,clean_count hd hp ht h⟩

#print axioms clean_count
#print axioms clean_exterior

end WeightProof.Anchor
