import MixedFaces

/-!
When at most one diagonal simplex lacks a large coset, all low
nonconstant target words would have to get their three copies from
that one simplex. The constant word then has no way to cancel its
boundary in positive even degree.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.SmallBudget SixPoint.MixedFaces WeightProof
open scoped Classical

namespace SixPoint.LowTarget

variable {G : Type} [Group G] {d k : ℕ} {a : Chain (G × G)} {z : Chain G}
  {w : Slat (G × G)}

theorem of_touches {s t : Slat G} (h : s.Touches t) :
    (entries t.core).card ≤ (entries s).card ∧ (entries s).card ≤ (entries t.core).card + 1 := by
  have e : (entries t.core).card = (entries t).card := by
    rw [core, tag, entries_map, Finset.card_image_of_injective _ (fun _ _ => mul_right_cancel)]
  rw [e]
  obtain ⟨b,hb⟩ := missing h
  refine ⟨Finset.card_le_card (fun _ hx => mem_entries.mpr
    (vertex_up h (mem_entries.mp hx))), ?_⟩
  have hs : entries s ⊆ insert b (entries t) := by
    intro x hx
    exact Finset.mem_insert.mpr ((hb x (mem_entries.mp hx)).imp_right mem_entries.mpr)
  exact (Finset.card_le_card hs).trans (Finset.card_insert_le ..)

theorem from_word {s t : Slat G} (h : bd (one s) t ≠ 0) :
    (entries t).card ≤ (entries s).card ∧ (entries s).card ≤ (entries t).card + 1 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := face_of_boundary h
  have he : u = s := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
  subst u
  exact of_touches hv

/-- A positive even cycle with no two-vertex terms cannot have a
constant term. This uses the ordinary bar complex, with repetitions. -/
theorem remove_constant (hd : 0 < d) (he : Even d)
    (hz : z ∈ Cycle G d) (hk : 3 ≤ k)
    (h : ∀ s ∈ z.support, (∃ x, vertex s x ∧ x ≠ 1) → k ≤ (entries s).card) :
    ∀ s ∈ z.support, k ≤ (entries s).card := by
  intro s hs
  by_contra! hlow
  have hc : ∀ x, vertex s x → x = 1 := by
    intro x hx
    by_contra hn
    exact hlow.not_ge (h s hs ⟨x,hx,hn⟩)
  have hslen : s.len = d := ((Finsupp.mem_supported _ _).mp hz.1 hs).1
  obtain ⟨t,ht⟩ := Finsupp.support_nonempty_iff.mpr (nonzero_face (s := s)
    (hslen.symm ▸ hd) (hslen.symm ▸ he))
  have bt := Finsupp.mem_support_iff.mp ht
  have hcard : (entries t).card ≤ 1 :=
    (from_word bt).1.trans (Finset.card_le_one.mpr fun x hx y hy =>
      (hc x (mem_entries.mp hx)).trans (hc y (mem_entries.mp hy)).symm)
  have bc : bd z = 0 := hz.2
  rw [expand z, map_sum] at bc
  have eq := DFunLike.congr_fun bc t
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem s hs, map_smul,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at eq
  · exact mul_ne_zero (Finsupp.mem_support_iff.mp hs) bt eq
  intro v hv hne
  rw [map_smul, Finsupp.smul_apply]
  suffices hh : bd (one v) t = 0 by rw [hh, smul_zero]
  by_contra hn
  have := (from_word hn).2
  apply hne
  refine constant_eq (((Finsupp.mem_supported _ _).mp hz.1 hv).1.trans hslen.symm) ?_ hc
  intro x hx
  by_contra h'
  have := h v hv ⟨x,hx,h'⟩
  omega

theorem lower (hd : 2 ≤ d) (he : Even d) (hk : 3 ≤ k)
    (hz : z ∈ Cycle G d) (ha : a ∈ Graded _ (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hw : w ∈ a.support)
    (hall : ∀ s ∈ a.support, s ≠ w → ∃ i, large i (k+1) s) :
    ∀ t ∈ z.support, k ≤ (entries t).card := by
  apply remove_constant (by omega) he hz hk
  intro s hs hn
  by_contra! hc
  have faces (i : Fin 3) : ∃ t, w.Touches t ∧ t.core = s.map (inc G i) := by
    obtain ⟨u,hu,t,ht,e⟩ := face_of_boundary (mapped i hs ea)
    have h : u = w := by
      by_contra hne
      obtain ⟨j,hj⟩ := hall u hu hne
      have hf := face_down ht hj
      rw [e, large_inc j i (by omega)] at hf
      exact hc.not_ge hf.2
    exact ⟨t,h ▸ ht,e⟩
  obtain ⟨l,hl,el⟩ := faces 1
  obtain ⟨r,hr,er⟩ := faces 2
  obtain ⟨t,ht,et⟩ := faces 0
  have wl : w.len = d+1 := ((Finsupp.mem_supported _ _).mp ha hw).1
  exact three_faces ((Finsupp.mem_supported _ _).mp hz.1 hs).2 hn (by omega) hl hr ht el er et

theorem exclude (hz : z ∈ Cycle G 4) (ha : a ∈ Graded _ 5)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hw : w ∈ a.support)
    (hall : ∀ s ∈ a.support, s ≠ w → ∃ i, large i 4 s) :
    ∀ t ∈ z.support, 3 ≤ (entries t).card :=
  lower (by decide) (by decide) le_rfl hz ha ea hw hall

/-- A gap in vertex counts separates a cycle into two cycles. -/
theorem split (hz : z ∈ Cycle G d)
    (h : ∀ s ∈ z.support, (entries s).card + 2 ≤ k ∨ k ≤ (entries s).card) :
    z.filter (count k) ∈ Cycle G d ∧ z.filter (fun t => ¬ count k t) ∈ Cycle G d := by
  let y := z.filter (count k)
  let x := z.filter (fun t => ¬ count k t)
  have he : y + x = z := Finsupp.filter_add_filter_not z (count k)
  have hy : y ∈ Graded G d := (Finsupp.mem_supported _ _).mpr (by
    intro t ht
    unfold y at ht
    rw [Finsupp.support_filter] at ht
    exact (Finsupp.mem_supported _ _).mp hz.1 (Finset.mem_filter.mp ht).1)
  have small {w : Chain G} {t : Slat G} (ht : bd w t ≠ 0) :
      ∃ s ∈ w.support, (entries t).card ≤ (entries s).card ∧
        (entries s).card ≤ (entries t).card + 1 := by
    by_contra! hn
    rw [expand w, map_sum, Finsupp.finsetSum_apply] at ht
    apply ht
    apply Finset.sum_eq_zero
    intro s hs
    rw [map_smul, Finsupp.smul_apply]
    suffices bd (one s) t = 0 by rw [this, smul_zero]
    by_contra hq
    exact (hn s hs (from_word hq).1).not_ge (from_word hq).2
  have by' : bd y = 0 := by
    ext t
    rw [Finsupp.zero_apply]
    by_contra hn
    obtain ⟨s,hs,_,h1⟩ := small hn
    unfold y at hs
    rw [Finsupp.support_filter] at hs
    have hc : k ≤ (entries s).card := (Finset.mem_filter.mp hs).2
    have ee : bd z = 0 := hz.2
    rw [← he, map_add] at ee
    have hx : bd x t ≠ 0 := by
      intro hx
      apply hn
      have hh := DFunLike.congr_fun ee t
      rwa [Finsupp.add_apply, hx, add_zero, Finsupp.zero_apply] at hh
    obtain ⟨v,hv,h2,_⟩ := small hx
    unfold x at hv
    rw [Finsupp.support_filter] at hv
    obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
    have := (h v hv).resolve_right hv'
    omega
  have hym : y ∈ Cycle G d := ⟨hy,by'⟩
  refine ⟨hym, ?_⟩
  change x ∈ Cycle G d
  rw [eq_sub_of_add_eq' he]
  exact (Cycle G d).sub_mem hz hym

#print axioms of_touches
#print axioms from_word
#print axioms remove_constant
#print axioms lower
#print axioms exclude
#print axioms split

end SixPoint.LowTarget
