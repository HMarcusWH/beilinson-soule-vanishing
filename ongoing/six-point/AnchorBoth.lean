import AnchorClean
import Avoid

/-!
Count the two ends of the exterior witness together. The condition on
the intersection of the images is essential. It bounds every intersection
of opposite blocks by one vertex.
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

def ends (U : Subgroup H) (d : ℕ) (b : Chain H) :=
  b.support.filter (Layer U d) ∪ top U d b

theorem ends_sub : ends U d b ⊆ b.support :=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem ends_large {s : Slat H} (hs : s ∈ ends U d b) : high U d s := by
  rcases Finset.mem_union.mp hs with hs | hs
  · exact (Finset.mem_filter.mp hs).2.2.1
  obtain ⟨E,hE,hk,he⟩ := (Finset.mem_filter.mp hs).2.1
  exact ⟨E,hE,by omega,he⟩

theorem ends_size (hp : Required U d b ∧ targetCount d ≤ (top U d b).card) :
    d + targetCount d ≤ (ends U d b).card := by
  have dis : Disjoint (b.support.filter (Layer U d)) (top U d b) :=
    Finset.disjoint_left.mpr fun _ hv hw =>
      (Finset.mem_filter.mp hv).2.2.2 (Finset.mem_filter.mp hw).2.1
  rw [ends,Finset.card_union_of_disjoint dis]
  exact Nat.add_le_add hp.1.multiplicity hp.2

theorem opposite (hf : Avoid.Free L J b) (hb : b ∈ Graded H (d+1))
    {s : Slat H} (hs : s ∈ b.support)
    (hl : high L.range d s) (hj : high J.range k s) : k ≤ 3 := by
  obtain ⟨E,hE,hk,he⟩ := hl
  obtain ⟨F,hF,hm,hf'⟩ := hj
  have hc : (E ∩ F).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hxe,hxf⟩ := Finset.mem_inter.mp hx
    obtain ⟨hye,hyf⟩ := Finset.mem_inter.mp hy
    exact hf s hs x (hE hxe) y (hE hye) ⟨he x hxe y hye,hf' x hxf y hyf⟩
  have := Finset.card_union_add_card_inter E F
  have := (Finset.card_le_card (Finset.union_subset hE hF)).trans (entries_le s)
  have := ((Finsupp.mem_supported _ _).mp hb hs).1
  omega

def jointMinimum (d : ℕ) := 2*(d + targetCount d) + (d-4)

theorem joint_count (hd : 4 ≤ d) (hf : Avoid.Free L J b) (hb : b ∈ Graded H (d+1))
    (hl : Required L.range d b ∧ targetCount d ≤ (top L.range d b).card)
    (hj : Required J.range d b ∧ targetCount d ≤ (top J.range d b).card)
    (h : ∀ k, 2 ≤ k → k ≤ d+1 → Wide d (seam J.range k b)) :
    jointMinimum d ≤ b.support.card := by
  let V := ends L.range d b ∪ ends J.range d b
  let T := b.support \ V
  have dis : Disjoint (ends L.range d b) (ends J.range d b) := by
    refine Finset.disjoint_left.mpr fun s hs ht => ?_
    have := opposite hf hb (ends_sub hs) (ends_large hs) (ends_large ht)
    omega
  have pick (i : Fin (d-4)) :
      ∃ s : ↥T, high J.range (i.val+4) s.val ∧ ¬ high J.range (i.val+5) s.val := by
    obtain ⟨t,htt,_⟩ := (h (i.val+4) (by omega) (by omega)).2.2
    obtain ⟨_,_,s,hs,hh,hn,_⟩ := location htt
    refine ⟨⟨s,Finset.mem_sdiff.mpr ⟨hs,?_⟩⟩,hh,hn⟩
    intro hv
    rcases Finset.mem_union.mp hv with hv | hw
    · have := opposite hf hb hs (ends_large hv) hh
      omega
    obtain ⟨E,hE,hk,he⟩ := ends_large hw
    exact hn ⟨E,hE,by omega,he⟩
  choose g hg using pick
  have aux (i j : Fin (d-4)) (he : g i = g j) : i.val ≤ j.val := by
    by_contra! hgt
    obtain ⟨E,hE,hk,hs⟩ := (hg i).1
    rw [he] at hE
    exact (hg j).2 ⟨E,hE,by omega,hs⟩
  have inj : Function.Injective g := fun i j he => Fin.ext (le_antisymm (aux i j he) (aux j i he.symm))
  have hcard := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin,Fintype.card_coe] at hcard
  have hsub : V ⊆ b.support := Finset.union_subset ends_sub ends_sub
  unfold T at hcard
  rw [Finset.card_sdiff_of_subset hsub] at hcard
  have hs : 2*(d + targetCount d) ≤ V.card := by
    unfold V
    rw [Finset.card_union_of_disjoint dis,two_mul]
    exact Nat.add_le_add (ends_size hl) (ends_size hj)
  have := Finset.card_le_card hsub
  unfold jointMinimum
  omega

#print axioms ends_sub
#print axioms ends_large
#print axioms ends_size
#print axioms opposite
#print axioms joint_count

end WeightProof.Anchor
