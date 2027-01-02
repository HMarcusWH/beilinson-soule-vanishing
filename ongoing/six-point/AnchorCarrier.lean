import AnchorFlow

/-!
The alternating homotopy is local on every finite set of vertices. On a
set of size at most d+1, in degree d, one may take the mean over the
entire set. This also proves idempotence without counting permutations.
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

theorem from_sum {ι : Type} {I : Finset ι} {f : ι → Chain H}
    (ht : t ∈ (∑ i ∈ I, f i).support) : ∃ i ∈ I, t ∈ (f i).support := by
  by_contra! h
  rw [Finsupp.mem_support_iff,Finsupp.finsetSum_apply] at ht
  exact ht (Finset.sum_eq_zero fun i hi => Finsupp.notMem_support_iff.mp (h i hi))

theorem from_map (f : Chain H →ₗ[ℚ] Chain H) (ht : t ∈ (f x).support) :
    ∃ s ∈ x.support, t ∈ (f (one s)).support := by
  rw [expand x,map_sum] at ht
  obtain ⟨s,hs,hm⟩ := from_sum ht
  rw [map_smul] at hm
  exact ⟨s,hs,Finsupp.support_smul hm⟩

theorem from_one (ht : t ∈ (one s).support) : t = s := by
  simpa only [one,Finsupp.support_single _ (one_ne_zero : (1:ℚ) ≠ 0),
    Finset.mem_singleton] using ht

theorem from_raw (ht : t ∈ (raw x).support) : ∃ s ∈ x.support, entries t ⊆ entries s := by
  obtain ⟨s,hs,ha⟩ := from_map raw ht
  exact ⟨s,hs,subset_touch (incident ha)⟩

def Within (S : Finset H) (x : Chain H) : Prop :=
  ∀ s ∈ x.support, entries s ⊆ S

theorem within_raw {S : Finset H} (h : Within S x) : Within S (Slat.raw x) := by
  intro t ht
  obtain ⟨s,hs,hsub⟩ := from_raw ht
  exact hsub.trans (h s hs)

theorem within_one (h : entries s ⊆ S) : Within S (one s) :=
  fun _ ht => from_one ht ▸ h

theorem alternate_within (hx : x ∈ Degree H d) (h : Within S x) :
    Within S (alternate d x) := by
  induction d generalizing x with
  | zero => rwa [alternate_zero]
  | succ d ih =>
    intro t ht
    obtain ⟨s,hs,ha⟩ := from_map _ ht
    have hl : s.len = d+1 := (Finsupp.mem_supported _ _).mp hx hs
    have hm : one s ∈ Degree H (d+1) := Finsupp.single_mem_supported _ _ hl
    have hr : raw (one s) ∈ Degree H d := raw_degree hm
    have hr' := ih hr (within_raw (within_one (h s hs)))
    rw [alternate_recur hl] at ha
    obtain ⟨v,hv,hv'⟩ := from_sum (Finsupp.support_smul ha)
    obtain ⟨u,hu,hu'⟩ := from_map _ hv'
    rw [cone_one] at hu'
    rw [from_one hu',entries]
    exact Finset.insert_subset (h s hs hv) (hr' u hu)

private theorem universal_mean (hd : S.card ≤ d+2) (hs : s.len = d+1) (he : entries s ⊆ S) :
    alternate (d+1) (one s) = (S.card : ℚ)⁻¹ •
      ∑ v ∈ S, cone v (alternate d (raw (one s))) := by
  by_cases h : (entries s).card ≤ d+1
  · have hh : alternate d (raw (one s)) = 0 := by
      have hh := alternate_raw (d+1) (one s)
      rwa [alternate_kill hs h,map_zero,Nat.add_sub_cancel,eq_comm] at hh
    simp only [alternate_kill hs h,hh,map_zero,Finset.sum_const_zero,smul_zero]
  rw [← Finset.eq_of_subset_of_card_le he (by omega)]
  exact alternate_recur hs

theorem common_mean (hd : S.card ≤ d+2) (hx : x ∈ Degree H (d+1)) (h : Within S x) :
    alternate (d+1) x = (S.card : ℚ)⁻¹ • ∑ v ∈ S, cone v (alternate d (raw x)) := by
  rw [expand x]
  simp only [map_sum,map_smul]
  rw [Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hl : s.len = d+1 := (Finsupp.mem_supported _ _).mp hx hs
  rw [universal_mean hd hl (h s hs),smul_comm,Finset.smul_sum]

theorem idempotent (hx : x ∈ Degree H d) :
    alternate d (alternate d x) = alternate d x := by
  induction d generalizing x with
  | zero => rw [alternate_zero]
  | succ d ih =>
    rw [expand x]
    simp only [map_sum,map_smul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hl : s.len = d+1 := (Finsupp.mem_supported _ _).mp hx hs
    have hm : one s ∈ Degree H (d+1) := Finsupp.single_mem_supported _ _ hl
    have hc : (entries s).card ≤ d+2 := (entries_le s).trans (by omega)
    have hsub := alternate_within hm (within_one (Finset.Subset.refl _))
    rw [common_mean hc (alternate_degree hm).1 hsub, alternate_raw,Nat.add_sub_cancel,
      ih (raw_degree hm),alternate_recur hl]

#print axioms from_sum
#print axioms from_map
#print axioms from_one
#print axioms from_raw
#print axioms within_raw
#print axioms within_one
#print axioms alternate_within
#print axioms common_mean
#print axioms idempotent

end WeightProof.Anchor
