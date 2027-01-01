import FullFaces

/-!
# Counting only the terms with at least d vertices

A lower bound on the number of partners of a full simplex gives a
lower bound on the number of sources needed in each direction. Repeated
terms with fewer than d vertices cannot be partners. Consequently there
is no restriction on the number of such terms.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.PureCut WeightProof
open scoped Classical

namespace SixPoint.HighSources

variable {G : Type} [Group G] {d w : ℕ} {a : Chain (G × G)} {z : Chain G}

/-- A cycle containing a full simplex needs at least w simplices with
at least d distinct vertices. -/
def Width (G : Type) [Group G] (d w : ℕ) : Prop :=
  ∀ x ∈ Cycle G d, ∀ t ∈ x.support, d < (entries t).card →
    w ≤ (x.support.filter (Diagonal.count d)).card

/-- The uniform cost of projection followed by a filling on repeated terms. -/
def cost (d m n : ℕ) := n + (m + n*(d+2)) * Degenerate.price d

theorem finish {v : Chain G} (hw : Width G d w) (hz : z ∈ Cycle G d)
    (hv : v ∈ Graded G (d+1)) {n : ℕ} (hcv : v.support.card ≤ n)
    (hsmall : ((z - bd v).support.filter (Diagonal.count d)).card < w) :
    ∃ u ∈ Graded G (d+1), bd u = z ∧ u.support.card ≤ cost d z.support.card n := by
  have hr : z - bd v ∈ Cycle G d := (Cycle G _).sub_mem hz (boundary_le ⟨v, hv, rfl⟩)
  have he (t) (ht : t ∈ (z - bd v).support) : (entries t).card ≤ d :=
    le_of_not_gt (fun h => hsmall.not_ge (hw _ hr _ ht h))
  have cu : (z - bd v).support.card ≤ z.support.card + n * (d+2) := by
    refine (Cone.sub_bound z (bd v)).trans (Nat.add_le_add (le_refl _) ?_)
    rw [bd_eq]
    exact (Cone.map_bound core _).trans ((Cone.raw_bound (graded_le hv)).trans
      (Nat.mul_le_mul_right _ hcv))
  obtain ⟨u, hu, eu, hu'⟩ := Degenerate.fill hr he
  refine ⟨v+u, (Graded G _).add_mem hv hu, by rw [map_add, eu, add_sub_cancel], ?_⟩
  exact (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add hcv (hu'.trans (Nat.mul_le_mul_right _ cu))))

theorem sparse (hd : 3 ≤ d) (hw : Width G d w) (hz : z ∈ Cycle G d)
    (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (i : Fin 3) (hi : (sources a i).card < w) :
    ∃ u ∈ Graded G (d+1), bd u = z ∧ u.support.card ≤ cost d z.support.card a.support.card := by
  obtain ⟨v, hv, hcv, hs⟩ := reduce_high hd ha ea i
  have hsub : (part a i).support ⊆ a.support := by
    rw [part, Finsupp.support_filter]
    exact Finset.filter_subset _ _
  exact finish hw hz hv (hcv.trans (Finset.card_le_card hsub)) (hs.trans_lt hi)

theorem count (hd : 3 ≤ d) (ha : a ∈ Graded (G × G) (d+1))
    (h : ∀ i k, 3 ≤ k → k ≤ d → ∃ s ∈ a.support, FullFaces.crossing d k i s)
    (hs : ∀ i, w ≤ (sources a i).card) : 2*(d-2) + 3*w ≤ a.support.card := by
  let U := Finset.univ.biUnion (sources a)
  have hu : U ⊆ a.support := by
    intro s hs
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_filter.mp hi).1
  have dis : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (sources a) := by
    intro i _ j _ hne
    refine Finset.disjoint_left.mpr ?_
    intro s hi hj
    exact hne (source_color hj (Finset.mem_filter.mp hi).2.1)
  have hk : 3*w ≤ U.card := by
    unfold U
    rw [Finset.card_biUnion dis]
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hb
  have hsub : (a.support.filter fun s => ∀ j, s ∉ sources a j) ⊆ a.support \ U := by
    intro s hs
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_sdiff.mpr ⟨hs, fun hm => ?_⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
    exact hn i hi
  have hl := (FullFaces.many_unused hd ha h).trans (Finset.card_le_card hsub)
  rw [Finset.card_sdiff_of_subset hu] at hl
  have := Finset.card_le_card hu
  omega

theorem fill (hd : 3 ≤ d) (hw : Width G d w) (hz : z ∈ Cycle G d)
    (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : a.support.card < 2*(d-2) + 3*w) :
    ∃ u ∈ Graded G (d+1), bd u = z ∧ u.support.card ≤ cost d z.support.card a.support.card := by
  by_cases h : ∀ i k, 3 ≤ k → k ≤ d → ∃ s ∈ a.support, FullFaces.crossing d k i s
  · have hs : ¬ ∀ i, w ≤ (sources a i).card := fun hb => hc.not_ge (count hd ha h hb)
    push Not at hs
    obtain ⟨i, hi⟩ := hs
    exact sparse hd hw hz ha ea i hi
  push Not at h
  obtain ⟨i, k, hk, hkd, hn⟩ := h
  exact FullFaces.fill (by omega) (by omega) hz ha ea hn

#print axioms finish
#print axioms sparse
#print axioms count
#print axioms fill

end SixPoint.HighSources
