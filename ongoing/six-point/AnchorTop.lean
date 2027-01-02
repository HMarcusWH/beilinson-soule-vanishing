import AnchorExterior
import AnchorBudget
import Harmonic

/-!
For a witness with no repeated vertices, count the full faces in the
top layer without any retraction of the ambient subgroup. The projection
error itself represents the given nonzero class.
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

def top (U : Subgroup H) (d : ℕ) (b : Chain H) :=
  b.support.filter fun s => high U (d+1) s ∧ ¬ Inside U s

private theorem top_face {s t : Slat H} (hs : d+2 ≤ (entries s).card)
    (ht : t ∈ (edge U (one s)).support) :
    ¬ Inside U s ∧ s.Touches t ∧ Inside U t ∧ d+1 ≤ (entries t).card := by
  by_cases hn : Inside U s
  · simp [edge_inside hn] at ht
  rw [edge_outside hn] at ht
  change t ∈ ((raw (one s)).filter (Inside U)).support at ht
  rw [Finsupp.support_filter] at ht
  obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
  have hh := incident ht
  refine ⟨hn,hh,he,?_⟩
  obtain ⟨x,hx⟩ := missing hh
  have sub : entries s ⊆ insert x (entries t) := fun y hy =>
    Finset.mem_insert.mpr ((hx y (mem_entries.mp hy)).imp_right mem_entries.mpr)
  have := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
  omega

private theorem top_single (hd : 1 ≤ d) {s t u : Slat H}
    (hl : s.len = d+1) (hs : d+2 ≤ (entries s).card)
    (ht : t ∈ (edge U (one s)).support) (hu : u ∈ (edge U (one s)).support) : t = u := by
  obtain ⟨hn,ht,he,hct⟩ := top_face hs ht
  obtain ⟨_,hu,hf,hcu⟩ := top_face hs hu
  have sub := Finset.union_subset (subset_touch ht) (subset_touch hu)
  have cle := (Finset.card_le_card sub).trans (entries_le s)
  have := Finset.card_union_add_card_inter (entries t) (entries u)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (entries t ∩ entries u).card by omega)
  obtain ⟨hxt,hxu⟩ := Finset.mem_inter.mp hx
  have su : entries t ⊆ entries u := by
    by_contra h
    obtain ⟨y,hyt,hyu⟩ := Finset.not_subset.mp h
    have hsub : insert y (entries u) ⊆ entries t ∪ entries u :=
      Finset.insert_subset (Finset.mem_union_left _ hyt) Finset.subset_union_right
    have hsize := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hyu] at hsize
    have heq := Finset.eq_of_subset_of_card_le sub (by have := entries_le s; omega)
    have hh (v) (hv : v ∈ entries s) : v*x⁻¹ ∈ U := by
      rw [← heq,Finset.mem_union] at hv
      exact hv.elim (fun h => he _ h _ hxt) (fun h => hf _ h _ hxu)
    apply hn
    intro v hv w hw
    simpa [mul_inv_rev,← mul_assoc] using U.mul_mem (hh v hv) (U.inv_mem (hh w hw))
  obtain ⟨T,hT,h⟩ := Harmonic.retaining s _ (subset_touch ht)
  exact Finset.card_le_one.mp (show T.card ≤ 1 by omega)
    _ (h _ ht (Finset.Subset.refl _)) _ (h _ hu su)

theorem top_bound (U : Subgroup H) (hd : 1 ≤ d) (hb : b ∈ Graded H (d+1))
    (hf : ∀ s ∈ b.support, d+1 < (entries s).card) :
    (N (edge U b)).support.card ≤ (top U d b).card := by
  refine (map_bound core _).trans ?_
  have hsub : (edge U b).support ⊆ (top U d b).biUnion fun s => (edge U (one s)).support := by
    intro t ht
    obtain ⟨s,hs,hh⟩ := from_map _ ht
    obtain ⟨hn,hst,he,hc⟩ := top_face (hf s hs) hh
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr
      ⟨hs,⟨entries t,subset_touch hst,hc,he⟩,hn⟩,hh⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have h (s) (hs : s ∈ top U d b) : (edge U (one s)).support.card ≤ 1 := by
    have hm := (Finset.mem_filter.mp hs).1
    have hl := ((Finsupp.mem_supported _ _).mp hb hm).1
    exact Finset.card_le_one.mpr (fun _ ht _ hu => top_single hd hl (hf _ hm) ht hu)
  simpa only [Finset.sum_const,smul_eq_mul,Nat.mul_one] using Finset.sum_le_sum h

theorem top_lower (hd : 4 ≤ d) (hq : q ≠ 0) (hz : z ∈ Cycle G d) (hb : b ∈ Graded H (d+1))
    (eb : bd b = p • push L z - q • push J z) (hs : Separates U L J z)
    (hf : ∀ s ∈ b.support, d+1 < (entries s).card)
    (hf' : ∀ s ∈ z.support, d < (entries (s.map L)).card)
    (hn : push J z ∉ Boundary H d) : targetCount d ≤ (top U d b).card := by
  have skip : select U (push L z) = 0 := by
    rw [expand z,map_sum,map_sum]
    refine Finset.sum_eq_zero fun s hm => ?_
    have hi : ¬ Inside U (s.map L) := fun h =>
      no_large (transverse hs _ hm) (by omega : 2 ≤ d) ⟨_,Finset.Subset.refl _,(hf' s hm).le,h⟩
    rw [map_smul,map_smul,push_one,select_one,ite_eq_right hi,smul_zero]
  let r := N (edge U b)
  have hkept := (keep_push d z hs.1).2
  have er : r = -(q • push J z) - bd (N (select U b)) := by
    unfold r
    rw [edge,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,map_sub,← select_N,
      ← bd_eq,eb,map_sub,map_smul,map_smul,skip,hkept,smul_zero,zero_sub,bd_N,bd_eq]
  have bdmem : bd (N (select U b)) ∈ Boundary H d :=
    ⟨_,N_graded (select_degree U (graded_le hb)).1,rfl⟩
  have hr : r ∈ Cycle H d := by
    rw [er]
    exact (Cycle H d).sub_mem ((Cycle H d).neg_mem
      ((Cycle H d).smul_mem _ (push_cycle J hz))) (boundary_le bdmem)
  have nr : r ∉ Boundary H d := by
    intro h
    have hh := (Boundary H d).add_mem h bdmem
    rw [er,sub_add_cancel] at hh
    exact hn (((Boundary H d).smul_mem_iff hq).mp ((Boundary H d).neg_mem_iff.mp hh))
  obtain ⟨_,hw,t,ht,he⟩ := wide hd hr nr
  apply le_trans _ (top_bound U (by omega) hb hf)
  change targetCount d ≤ r.support.card
  unfold targetCount
  split
  · rename_i h
    have h4 := hw h
    obtain ⟨k,hk⟩ := h
    rw [← two_mul] at hk
    subst d
    have := (Seven.width _ (q := k) (by omega) r hr t ht he).trans (Finset.card_filter_le ..)
    omega
  exact Finset.card_pos.mpr ⟨t,ht⟩

#print axioms top_bound
#print axioms top_lower

end WeightProof.Anchor
