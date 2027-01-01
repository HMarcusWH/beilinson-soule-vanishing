import FullFaces
import TopLayer
import ThreeCycle

/-!
# Fourteen diagonal terms in degree four and nineteen in degree six

Each failed projected cut supplies a simplex with distinct vertices.
The two factor directions together require at least 2(d−2) terms that
cannot supply a pure face. Counting the remaining sources gives a cut
with at most three terms left after the pure part is removed.

At most two simplices escape the large mixed layers. With at most one
tiny simplex the ordinary pure cut applies directly. With two tiny
simplices all other terms are large and mixed. In this case the terms
of the target with at most two vertices form a cycle of their own.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.SmallBudget SixPoint.MixedFaces SixPoint.PureCut WeightProof
open scoped Classical

namespace SixPoint.Fourteen

variable {G : Type} [Group G] {d q : ℕ} {a : Chain (G × G)} {z : Chain G}

/-- Simplices with at most three vertices can supply a two-vertex face. -/
def tiny (a : Chain (G × G)) := a.support.filter fun s => (entries s).card ≤ 3

omit [Group G] in
private theorem many (T : Fin 3 → Finset (Slat (G × G))) {m : ℕ}
    (huniq : ∀ i j s, s ∈ T i → s ∈ T j → i = j)
    (h : ∀ i, m ≤ (T i).card) : 3*m ≤ (Finset.univ.biUnion T).card := by
  have dis : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint T := by
    intro i _ j _ hne
    exact Finset.disjoint_left.mpr fun s hs ht => hne (huniq i j s hs ht)
  rw [Finset.card_biUnion dis]
  have hk := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hk

theorem few (hd : 4 ≤ d) (ha : a ∈ Graded (G × G) (d+1))
    (h : ∀ i k, 3 ≤ k → k ≤ d → ∃ s ∈ a.support, FullFaces.crossing d k i s)
    (hc : a.support.card ≤ 2*d+7) : ∃ i, (sources a i).card ≤ 3 := by
  by_contra! h'
  let U := Finset.univ.biUnion (sources a)
  have hk : 12 ≤ U.card := many (sources a) (m := 4)
    (fun _ _ _ hs ht => source_color ht (Finset.mem_filter.mp hs).2.1) h'
  have hu : U ⊆ a.support := by
    intro s hs
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_filter.mp hi).1
  have hsub : (a.support.filter fun s => ∀ j, s ∉ sources a j) ⊆ a.support \ U := by
    intro s hs
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_sdiff.mpr ⟨hs, fun hm => ?_⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
    exact hn i hi
  have hl := (FullFaces.many_unused (by omega) ha h).trans (Finset.card_le_card hsub)
  rw [Finset.card_sdiff_of_subset hu] at hl
  omega

private theorem lower (hd : 4 ≤ d) (he : Even d)
    (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : (tiny a).card ≤ 1) : ∀ t ∈ z.support, 3 ≤ (entries t).card := by
  apply LowTarget.remove_constant (by omega) he hz le_rfl
  intro r hr hn
  by_contra! h'
  have hit (i : Fin 3) : ∃ s : ↥(tiny a), ∃ t,
      s.val.Touches t ∧ t.core = r.map (inc G i) := by
    obtain ⟨s, hs, t, ht, et⟩ := face_of_boundary (mapped i hr ea)
    have h := (LowTarget.of_touches ht).2
    rw [et, entries_map] at h
    have := h.trans (Nat.succ_le_succ Finset.card_image_le)
    exact ⟨⟨s, Finset.mem_filter.mpr ⟨hs, by omega⟩⟩, t, ht, et⟩
  choose f t hf ef using hit
  have heq (i : Fin 3) := Finset.card_le_one.mp hc (f i).val (f i).property
    (f 0).val (f 0).property
  have hl : (f 0).val.len = d+1 := ((Finsupp.mem_supported _ _).mp ha
    (Finset.mem_filter.mp (f 0).property).1).1
  exact three_faces ((Finsupp.mem_supported _ _).mp hz.1 hr).2 hn (by omega)
    (show (f 0).val.Touches (t 1) by rw [← heq 1]; exact hf 1)
    (show (f 0).val.Touches (t 2) by rw [← heq 2]; exact hf 2)
    (hf 0) (ef 1) (ef 2) (ef 0)

/-- A local test that works at arbitrary total support. -/
theorem sparse (hd : 4 ≤ d) (he : Even d)
    (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : (tiny a).card ≤ 1) (i : Fin 3) (hi : (sources a i).card ≤ 3) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧ v.support.card ≤ ThreeCycle.bound d + a.support.card := by
  obtain ⟨v, hv, hcv, small⟩ := PureCut.reduce_large ha (lower hd he hz ha ea hc) ea i hc
  have hr : z - bd v ∈ Cycle G d := (Cycle G _).sub_mem hz (boundary_le ⟨v, hv, rfl⟩)
  obtain ⟨u, hu, eu, cu⟩ := ThreeCycle.fill hd he hr (small.trans hi)
  have hc' : (part a i).support ⊆ a.support := by
    rw [part, Finsupp.support_filter]
    exact Finset.filter_subset _ _
  exact ⟨u + v, (Graded G _).add_mem hu hv, by rw [map_add, eu, sub_add_cancel],
    (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add cu (hcv.trans (Finset.card_le_card hc'))))⟩


private theorem crossing_mixed {i : Fin 3} {k : ℕ} {s : Slat (G × G)}
    (hk : k ≤ d+1) (h : FullFaces.crossing d k i s) : mixed i s :=
  fun hp => FullFaces.maximum h
    ⟨entries s, Finset.Subset.refl _, (Nat.succ_le_succ hk).trans (FullFaces.full h), hp⟩

private theorem reserve (hq : 2 ≤ q) (ha : a ∈ Graded (G × G) (2*q+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (h : ∀ i k, 3 ≤ k → k ≤ 2*q+1 → ∃ s ∈ a.support, FullFaces.crossing (2*q) k i s)
    (i : Fin 3) : 2*q ≤ (TopLayer.mixedLayer a i (q+2)).card := by
  let T := TopLayer.mixedLayer a i (q+2)
  let U := TopLayer.mixedLayer a i (2*q)
  obtain ⟨s, hs, hc⟩ := h i (2*q+1) (by omega) le_rfl
  have huge : q+2 ≤ U.card := TopLayer.thick hq ha ea hs hc.1 (crossing_mixed le_rfl hc)
  have hsub : U ⊆ T := by
    intro w hw
    obtain ⟨hw, hl, hm⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hw, smaller hl (by omega), hm⟩
  have hit (x : Fin (q-2)) : ∃ t : ↥(T \ U),
      FullFaces.crossing (2*q) (q+2+x.val) i t.val := by
    obtain ⟨t, ht, hc⟩ := h i (q+2+x.val) (by omega) (by omega)
    have h₁ : t ∈ T := Finset.mem_filter.mpr
      ⟨ht, smaller hc.1 (by omega), crossing_mixed (by omega) hc⟩
    have h₂ : t ∉ U := fun ht => FullFaces.maximum hc
      (smaller (Finset.mem_filter.mp ht).2.1 (by omega))
    exact ⟨⟨t, Finset.mem_sdiff.mpr ⟨h₁, h₂⟩⟩, hc⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro x y he
    have hy := hf y
    rw [← he] at hy
    refine Fin.ext ?_
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact FullFaces.maximum (hf x) (smaller hy.1 (by omega))
    · exact FullFaces.maximum hy (smaller (hf x).1 (by omega))
  have hk := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset hsub] at hk
  have := Finset.card_le_card hsub
  change 2*q ≤ T.card
  omega

private theorem all_large (hq : 2 ≤ q) (ha : a ∈ Graded (G × G) (2*q+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (h : ∀ i k, 3 ≤ k → k ≤ 2*q+1 → ∃ s ∈ a.support, FullFaces.crossing (2*q) k i s)
    (hc : a.support.card ≤ 6*q+2) (ht : 2 ≤ (tiny a).card) :
    (tiny a).card ≤ 2 ∧ ∀ s ∈ a.support, s ∉ tiny a →
      5 ≤ (entries s).card ∧ ∀ i, mixed i s := by
  let T := fun i => TopLayer.mixedLayer a i (q+2)
  let U := Finset.univ.biUnion T
  have hu : 3*(2*q) ≤ U.card := by
    refine many T ?_ (reserve hq ha ea h)
    intro i j s hs hu
    obtain ⟨hs, hl, _⟩ := Finset.mem_filter.mp hs
    exact unique_direction ((Finsupp.mem_supported _ _).mp ha hs).1 hl
      (Finset.mem_filter.mp hu).2.1
  have high (s) (hs : s ∈ U) :
      s ∈ a.support ∧ 5 ≤ (entries s).card ∧ ∀ i, mixed i s := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨hs, hl, hm⟩ := Finset.mem_filter.mp hi
    refine ⟨hs, ?_, mixed_all (smaller hl (by omega)) hm⟩
    obtain ⟨E, hE, hk, hp⟩ := hl
    have hne : ¬ entries s ⊆ E := fun he => hm (fun x hx y hy => hp x (he hx) y (he hy))
    have := Finset.card_lt_card (show E ⊂ entries s from ⟨hE, hne⟩)
    omega
  have hsub : U ⊆ a.support := fun s hs => (high s hs).1
  have hsub' : tiny a ⊆ a.support \ U := by
    intro s hs
    obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_sdiff.mpr ⟨hs, fun hu => ?_⟩
    have := (high s hu).2.1
    omega
  have bound : (a.support \ U).card ≤ 2 := by rw [Finset.card_sdiff_of_subset hsub]; omega
  have e := Finset.eq_of_subset_of_card_le hsub' (bound.trans ht)
  refine ⟨(Finset.card_le_card hsub').trans bound, fun s hs hn => (high s ?_).2⟩
  by_contra hu
  exact hn (e.symm ▸ Finset.mem_sdiff.mpr ⟨hs, hu⟩)


private theorem no_three
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (ht : (tiny a).card ≤ 2)
    (hall : ∀ s ∈ a.support, s ∉ tiny a → 5 ≤ (entries s).card ∧ ∀ i, mixed i s)
    (r : Slat G) (hr : r ∈ z.support) : (entries r).card + 2 ≤ 4 ∨ 4 ≤ (entries r).card := by
  by_contra hn
  have he : (entries r).card = 3 := by omega
  have hit (i : Fin 3) : ∃ s : ↥(tiny a), ∃ t,
      s.val.Touches t ∧ t.core = r.map (inc G i) := by
    obtain ⟨s, hs, t, ht, et⟩ := face_of_boundary (mapped i hr ea)
    have h := (LowTarget.of_touches ht).2
    rw [et, entries_map] at h
    have := h.trans (Nat.succ_le_succ Finset.card_image_le)
    have hm : s ∈ tiny a := by
      by_contra hn
      have := (hall s hs hn).1
      omega
    exact ⟨⟨s, hm⟩, t, ht, et⟩
  choose f t hf ef using hit
  have inj : Function.Injective f := by
    intro i j h
    have hj := hf j
    rw [← h] at hj
    have hi : large i 3 (f i).val := by
      apply face_up (hf i)
      rw [ef]
      exact (large_inc i i (by decide : 2 ≤ 3) r).mpr ⟨rfl, he.ge⟩
    exact direction hi hj (ef j)
  have := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin, Fintype.card_coe] at this
  omega

private theorem two_tiny (hd : 4 ≤ d) (he : Even d)
    (hz : z ∈ Cycle G d)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (ht : (tiny a).card ≤ 2)
    (hall : ∀ s ∈ a.support, s ∉ tiny a → 5 ≤ (entries s).card ∧ ∀ i, mixed i s)
    (i : Fin 3) (hi : (sources a i).card ≤ 3) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧
      v.support.card ≤ ThreeCycle.bound d + z.support.card * Degenerate.price d := by
  obtain ⟨hy, hx⟩ := LowTarget.split hz (no_three ea ht hall)
  let y := z.filter (Diagonal.count 4)
  let x := z.filter (fun t => ¬Diagonal.count 4 t)
  have hit (r : ↥y.support) : ∃ s : ↥(sources a i), ∃ t,
      s.val.Touches t ∧ t.core = r.val.map (inc G i) := by
    have hr := r.property
    unfold y at hr
    simp only [Finsupp.support_filter] at hr
    obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hr
    obtain ⟨s, hs, t, ht, et⟩ := face_of_boundary (mapped i hr ea)
    have h4 : large i 4 s := by
      apply face_up ht
      rw [et]
      exact (large_inc i i (by decide : 2 ≤ 4) r.val).mpr ⟨rfl, hl⟩
    have hne : s ∉ tiny a := by
      intro h
      have := (Finset.mem_filter.mp h).2
      obtain ⟨E, hE, h4, _⟩ := h4
      exact this.not_gt (h4.trans (Finset.card_le_card hE))
    exact ⟨⟨s, Finset.mem_filter.mpr ⟨hs, smaller h4 (by decide), (hall s hs hne).2 i,
      t, r.val, ht, et⟩⟩, t, ht, et⟩
  choose f t hf ef using hit
  have inj : Function.Injective f := by
    intro u v e
    have hv := hf v
    rw [← e] at hv
    obtain ⟨_, hl, hm, _⟩ := Finset.mem_filter.mp (f u).property
    exact Subtype.ext (unique_copy hl hm (hf u) hv (ef u) (ef v))
  have small := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, Fintype.card_coe] at small
  obtain ⟨u, hu, eu, cu⟩ := ThreeCycle.fill hd he hy (small.trans hi)
  have rep (r) (hr : r ∈ x.support) : (entries r).card ≤ d := by
    unfold x at hr
    rw [Finsupp.support_filter] at hr
    have hn : ¬4 ≤ (entries r).card := (Finset.mem_filter.mp hr).2
    omega
  have hsub : x.support ⊆ z.support := by
    unfold x
    rw [Finsupp.support_filter]
    exact Finset.filter_subset _ _
  obtain ⟨v, hv, ev, cv⟩ := Degenerate.fill hx rep
  exact ⟨u+v, (Graded G _).add_mem hu hv,
    by rw [map_add, eu, ev, Finsupp.filter_add_filter_not],
    (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add cu (cv.trans (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)))))⟩

/-- This covers up to fourteen diagonal terms in degree four and up to
nineteen in degree six, without restrictions on the other supports. -/
theorem general (hq : 2 ≤ q) (hz : z ∈ Cycle G (2*q)) (ha : a ∈ Graded (G × G) (2*q+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hsmall : a.support.card ≤ 6*q+2) (hc : a.support.card ≤ 4*q+7) :
    ∃ v ∈ Graded G (2*q+1), bd v = z ∧ v.support.card ≤ ThreeCycle.bound (2*q) + a.support.card +
      (z.support.card + a.support.card * (2*q+2)) * Degenerate.price (2*q) := by
  by_cases h : ∀ i k, 3 ≤ k → k ≤ 2*q+1 → ∃ s ∈ a.support, FullFaces.crossing (2*q) k i s
  · obtain ⟨i, hi⟩ := few (by omega) ha (fun i k hk hd => h i k hk (by omega)) (by omega)
    by_cases ht : (tiny a).card ≤ 1
    · obtain ⟨v, hv, ev, cv⟩ := sparse (by omega) (even_two_mul q) hz ha ea ht i hi
      exact ⟨v, hv, ev, cv.trans (Nat.le_add_right ..)⟩
    obtain ⟨ht', hall⟩ := all_large hq ha ea h hsmall (by omega)
    obtain ⟨v, hv, ev, cv⟩ := two_tiny (by omega) (even_two_mul q) hz ea ht' hall i hi
    exact ⟨v, hv, ev, cv.trans (Nat.add_le_add (Nat.le_add_right ..)
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))⟩
  push Not at h
  obtain ⟨i, k, hk, hd, hn⟩ := h
  obtain ⟨v, hv, ev, cv⟩ := FullFaces.fill (by omega) hd hz ha ea hn
  exact ⟨v, hv, ev, cv.trans (Nat.add_le_add (Nat.le_add_left ..) le_rfl)⟩

theorem fill (hz : z ∈ Cycle G 4) (ha : a ∈ Graded (G × G) 5)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : a.support.card ≤ 14) :
    ∃ v ∈ Graded G 5, bd v = z ∧ v.support.card ≤ ThreeCycle.bound 4 + a.support.card +
      (z.support.card + a.support.card * 6) * Degenerate.price 4 :=
  general (q := 2) le_rfl hz ha ea hc (by omega)

#print axioms few
#print axioms sparse
#print axioms general
#print axioms fill

end SixPoint.Fourteen
