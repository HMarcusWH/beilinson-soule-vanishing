import PureCut
import TopLayer
import LowBlock
import LowTarget
import ThreeCycle

/-!
# Thirteen diagonal terms in degree four

If each of the three large mixed layers has four terms, at most one
term lies outside them. Suppose every direction also had four mixed
sources of pure faces. There could be at most one non-source. The
three required coset maxima of size three would force the exceptional
term to be exactly this non-source, large in all three directions.
The cancellation argument of LowBlock rules out that case.

Thus after removing the pure part in a suitable direction, there is
a cycle with at most three terms. The pure part costs at most one.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.MixedFaces SixPoint.PureCut WeightProof
open scoped Classical

namespace SixPoint.Thirteen

variable {G : Type} [Group G] {a : Chain (G × G)} {z : Chain G} {w : Slat (G × G)}

private theorem cover {X : Type} {A : Finset X} (T : Fin 3 → Finset X)
    (hsub : ∀ i, T i ⊆ A)
    (huniq : ∀ i j s, s ∈ T i → s ∈ T j → i = j)
    (hfour : ∀ i, 4 ≤ (T i).card) (hc : A.card ≤ 13) :
    ∃ w ∈ A, ∀ s ∈ A, s ≠ w → ∃ i, s ∈ T i := by
  have dis : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint T := by
    intro i _ j _ hne
    exact Finset.disjoint_left.mpr fun s hs ht => hne (huniq i j s hs ht)
  let U := Finset.univ.biUnion T
  have hu : U ⊆ A := by
    intro s hs
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
    exact hsub i hi
  have hu' : 12 ≤ U.card := by
    unfold U
    rw [Finset.card_biUnion dis]
    have hk := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hfour i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hk
    exact hk
  have small : (A \ U).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hu]
    omega
  have ex : ∃ w ∈ A, ∀ s ∈ A, s ≠ w → s ∈ U := by
    by_cases h : (A \ U).Nonempty
    · obtain ⟨w, hw⟩ := h
      refine ⟨w, (Finset.mem_sdiff.mp hw).1, fun s hs hne => ?_⟩
      by_contra hn
      exact hne (Finset.card_le_one.mp small s (Finset.mem_sdiff.mpr ⟨hs, hn⟩) w hw)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    refine ⟨w, hu hw, fun s hs _ => ?_⟩
    by_contra hn
    exact h ⟨s, Finset.mem_sdiff.mpr ⟨hs, hn⟩⟩
  obtain ⟨w, hw, hall⟩ := ex
  refine ⟨w, hw, fun s hs hne => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hall s hs hne)
  exact ⟨i, hi⟩

private theorem high (ha : a ∈ Graded (G × G) 5)
    (h : ∀ i, 4 ≤ (TopLayer.mixedLayer a i 4).card)
    (hc : a.support.card ≤ 13) :
    ∃ w ∈ a.support, ∀ s ∈ a.support, s ≠ w → ∃ i, large i 4 s ∧ mixed i s := by
  have uniq (i j : Fin 3) (s) (hs : s ∈ TopLayer.mixedLayer a i 4)
      (ht : s ∈ TopLayer.mixedLayer a j 4) : i = j := by
    obtain ⟨hsa, hs', _⟩ := Finset.mem_filter.mp hs
    exact unique_direction (q := 2) ((Finsupp.mem_supported _ _).mp ha hsa).1
      hs' (Finset.mem_filter.mp ht).2.1
  obtain ⟨w, hw, hall⟩ := cover (fun i => TopLayer.mixedLayer a i 4)
    (fun _ => Finset.filter_subset _ _) uniq h hc
  refine ⟨w, hw, fun s hs hne => ?_⟩
  obtain ⟨i, hi⟩ := hall s hs hne
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private theorem two_others (i : Fin 3) : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  fin_cases i
  · exact ⟨1, 2, by decide⟩
  · exact ⟨0, 2, by decide⟩
  · exact ⟨0, 1, by decide⟩

/-- At least one direction receives at most three mixed sources. -/
theorem few_sources (ha : a ∈ Graded (G × G) 5)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hg : ¬ Gap 4 a) (hc : a.support.card ≤ 13)
    (hw : w ∈ a.support)
    (hall : ∀ s ∈ a.support, s ≠ w → ∃ i, large i 4 s ∧ mixed i s) :
    ∃ i, (sources a i).card ≤ 3 := by
  by_contra! h
  obtain ⟨v, hv, used⟩ := cover (sources a) (fun _ => Finset.filter_subset _ _)
    (fun _ _ _ hs ht => source_color ht (Finset.mem_filter.mp hs).2.1) h hc
  unfold Gap at hg
  push Not at hg
  have away (i : Fin 3) (hi : ¬ (large i 3 w ∧ ¬large i 4 w)) :
      large i 3 v ∧ ¬large i 4 v := by
    obtain ⟨s, hs, h3, h4⟩ := hg i 3 (by decide) (by decide)
    have hsw : s ≠ w := fun e => hi (e ▸ And.intro h3 h4)
    obtain ⟨j, hj, _⟩ := hall s hs hsw
    by_cases he : s = v
    · exact he ▸ And.intro h3 h4
    obtain ⟨k, hk⟩ := used s hs he
    have e := (source_color hk (smaller hj (by decide))).trans (source_color hk h3).symm
    exact (h4 (e ▸ hj)).elim
  have ew : w = v := by
    by_contra he
    obtain ⟨i, hi⟩ := used w hw he
    obtain ⟨j, k, hji, hki, hjk⟩ := two_others i
    obtain ⟨hj, hj'⟩ := away j (fun h => hji (source_color hi h.1))
    obtain ⟨hk, hk'⟩ := away k (fun h => hki (source_color hi h.1))
    obtain ⟨l, hl, _⟩ := hall v hv (Ne.symm he)
    exact LowBlock.conflict (i := l) (j := j) (k := k) ((Finsupp.mem_supported _ _).mp ha hv).1
      (fun e => hj' (e ▸ hl)) (fun e => hk' (e ▸ hl)) hjk hl hj hk
  subst v
  apply LowBlock.exclude ha ea hw
  · intro i
    by_contra hn
    exact hn (away i hn)
  intro s hs hne
  obtain ⟨i, hl, hm⟩ := hall s hs hne
  obtain ⟨j, hj⟩ := used s hs hne
  have e := source_color hj (smaller hl (by decide))
  subst j
  obtain ⟨_, _, _, t, _, ht, he⟩ := Finset.mem_filter.mp hj
  exact ⟨i, hl, hm, t, ht, pure_face he⟩


/-- The pure cut fills arbitrary-size witnesses whenever at most three
sources remain in one direction and the target has no tiny terms. -/
theorem fill_of_sources {d : ℕ} (hd : 4 ≤ d) (he : Even d)
    (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hlo : ∀ t ∈ z.support, 3 ≤ (entries t).card)
    (i : Fin 3) (hi : ∀ u ∈ a.support, ¬ mixed i u →
      ∀ s ∈ a.support, mixed i s → ∃ j, large j 3 s)
    (hs : (sources a i).card ≤ 3) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧
      v.support.card ≤ ThreeCycle.bound d + (part a i).support.card := by
  obtain ⟨v, hv, hcv, small⟩ := PureCut.reduce ha hlo ea i hi
  have hr : z - bd v ∈ Cycle G d := by
    refine ⟨(Graded G _).sub_mem hz.1 (bd_graded hv), ?_⟩
    change bd (z - bd v) = 0
    rw [map_sub, hz.2, bd_bd, sub_zero]
  obtain ⟨u, hu, eu, cu⟩ := ThreeCycle.fill hd he hr (small.trans hs)
  exact ⟨u + v, (Graded G _).add_mem hu hv, by rw [map_add, eu, sub_add_cancel],
    (Finset.card_le_card Finsupp.support_add).trans
      ((Finset.card_union_le ..).trans (Nat.add_le_add cu hcv))⟩

/-- A degree-four cycle with a diagonal witness of at most thirteen
terms fills uniformly in every group. -/
theorem fill (hz : z ∈ Cycle G 4) (ha : a ∈ Graded (G × G) 5)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : a.support.card ≤ 13) :
    ∃ v ∈ Graded G 5, bd v = z ∧ v.support.card ≤ max (ThreeCycle.bound 4 + 1)
      (a.support.card + (z.support.card + a.support.card * 6) * Degenerate.price 4) := by
  by_cases hg : Gap 4 a
  · obtain ⟨v, hv, he, hk⟩ := fill_of_gap hz ha ea hg
    exact ⟨v, hv, he, le_max_of_le_right (hk.trans (Nat.add_le_add (le_refl _)
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..))))⟩
  by_cases hm : ∀ i, 4 ≤ (TopLayer.mixedLayer a i 4).card
  · obtain ⟨w, hw, hall⟩ := high ha hm hc
    obtain ⟨i, hs⟩ := few_sources ha ea hg hc hw hall
    have hlo := LowTarget.exclude hz ha ea hw (fun s ht hn => by
      obtain ⟨j, hl, _⟩ := hall s ht hn
      exact ⟨j, hl⟩)
    have only (u) (hu : u ∈ a.support) (hn : ¬ mixed i u) : u = w := by
      by_contra he
      obtain ⟨j, hl, hj⟩ := hall u hu he
      exact hn (mixed_all hl hj i)
    have hi (u) (hu : u ∈ a.support) (hn : ¬ mixed i u)
        (s) (ht : s ∈ a.support) (hm : mixed i s) : ∃ j, large j 3 s := by
      have hne : s ≠ w := fun e => hn ((e.trans (only u hu hn).symm) ▸ hm)
      obtain ⟨j, hl, _⟩ := hall s ht hne
      exact ⟨j, smaller hl (by decide)⟩
    have hpart : (part a i).support.card ≤ 1 := by
      rw [part, Finsupp.support_filter]
      refine Finset.card_le_one.mpr ?_
      intro u hu s ht
      exact (only u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2).trans
        (only s (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2).symm
    obtain ⟨v, hv, he, hk⟩ := fill_of_sources le_rfl (by decide) hz ha ea hlo i hi hs
    exact ⟨v, hv, he, le_max_of_le_left (hk.trans (Nat.add_le_add_left hpart _))⟩
  push Not at hm
  obtain ⟨i, hi⟩ := hm
  have hp (s) (hs : s ∈ a.support) (hl : large i 5 s) :
      ∀ x ∈ entries s, ∀ y ∈ entries s, same i x y := by
    by_contra hn
    exact hi.not_ge (TopLayer.thick (q := 2) le_rfl ha ea hs hl hn)
  obtain ⟨v, hv, he, hk⟩ := Sharp.fill_pure (i := i) (by decide) hz ha ea hp
  exact ⟨v, hv, he, le_max_of_le_right hk⟩

#print axioms few_sources
#print axioms fill_of_sources
#print axioms fill

end SixPoint.Thirteen
