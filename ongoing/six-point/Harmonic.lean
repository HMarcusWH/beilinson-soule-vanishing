import Seven
import TopLayer

/-!
# Counting faces that retain a large coset

At size k above the middle, there is only one possible maximal coset.
In a simplex having k distinct vertices there, at most d+2−k deletions
can preserve all k of them when no vertices repeat. Each repetition
costs at most one more deletion. Only faces with at least d vertices
are needed, so there are at most two repetitions to pay for.

On the other side of a cut, each projected residual term with at least
d vertices requires such a deletion. This bounds the number of terms
in every layer separately.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.SmallBudget SixPoint.FullFaces SixPoint.HighSources WeightProof
open scoped Classical

namespace SixPoint.Harmonic

variable {X G : Type} {d q k w : ℕ}

/-- The number of deletions preserving a specified set of vertices is
at most the number of spare slots plus the number of repetitions. -/
theorem retaining (s : Slat X) (E : Finset X) (he : E ⊆ entries s) :
    ∃ T : Finset (Slat X), T.card + E.card + (entries s).card ≤ 2*(s.len+1) ∧
      ∀ t, s.Touches t → E ⊆ entries t → t ∈ T := by
  induction s generalizing E with
  | tip a =>
    refine ⟨∅, ?_, fun _ h => by cases h⟩
    have := Finset.card_le_card he
    simp only [entries, Finset.card_singleton, Finset.card_empty, len] at this ⊢
    omega
  | add a s ih =>
    cases s with
    | tip b =>
      let S : Finset (Slat X) := {tip a, tip b}
      let T := S.filter fun t => E ⊆ entries t
      refine ⟨T, ?_, ?_⟩
      · have hk : T.card ≤ 2 := (Finset.card_le_card (Finset.filter_subset _ S)).trans
          Finset.card_le_two
        have h₂ : (entries (add a (tip b))).card ≤ 2 := Finset.card_le_two
        have h₃ := Finset.card_le_card he
        by_cases hn : E.Nonempty
        · obtain ⟨x, hx⟩ := hn
          have hsingle (t) (ht : t ∈ T) : t = tip x ∧ E.card ≤ 1 := by
            obtain ⟨ht, ht'⟩ := Finset.mem_filter.mp ht
            have := ht' hx
            have := Finset.card_le_card ht'
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> simp_all [entries]
          by_cases h : T.Nonempty
          · have := (hsingle h.choose h.choose_spec).2
            have : T.card ≤ 1 := Finset.card_le_one.mpr
              (fun u hu v hv => (hsingle u hu).1.trans (hsingle v hv).1.symm)
            simp only [len]
            omega
          rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
          simp only [len]
          omega
        rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
        simp only [len]
        omega
      intro t ht hs
      refine Finset.mem_filter.mpr ⟨?_, hs⟩
      cases ht with
      | first | second => simp [S]
      | later _ h => cases h
    | add b u =>
      let s := add b u
      have sub (t : Slat X) (h : E ⊆ entries (add a t)) : E.erase a ⊆ entries t := by
        intro x hx
        obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (h hx)).resolve_left hne
      obtain ⟨T, hc, hT⟩ := ih _ (sub s he)
      let V := T.image (add a)
      have hv : V.card ≤ T.card := Finset.card_image_le
      have hl := Finset.card_insert_le a (entries s)
      have hk : E.card ≤ (E.erase a).card + 1 := by
        rw [Finset.card_erase_eq_ite]
        split <;> omega
      change T.card + (E.erase a).card + (entries s).card ≤ 2*(s.len+1) at hc
      by_cases h : E ⊆ entries s
      · refine ⟨insert s V, ?_, ?_⟩
        · change (insert s V).card + E.card + (insert a (entries s)).card ≤ 2*(s.len+1+1)
          have := Finset.card_insert_le s V
          by_cases hm : a ∈ E
          · rw [Finset.card_insert_of_mem (h hm)]
            omega
          rw [Finset.erase_eq_of_notMem hm] at hc
          omega
        intro t ht he'
        cases ht with
        | first => exact Finset.mem_insert_self ..
        | later _ ht =>
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, hT _ ht (sub _ he'), rfl⟩)
      refine ⟨V, ?_, ?_⟩
      · change V.card + E.card + (insert a (entries s)).card ≤ 2*(s.len+1+1)
        omega
      intro t ht he'
      cases ht with
      | first => exact (h he').elim
      | later _ ht => exact Finset.mem_image.mpr ⟨_, hT _ ht (sub _ he'), rfl⟩


variable [Group G] {a : Chain (G × G)} {z : Chain G} {i : Fin 3} {s : Slat (G × G)}
  {e : ℕ}

/-- The exact maximum in this direction, ignoring simplices with fewer
than d vertices. -/
def level (d : ℕ) (a : Chain (G × G)) (i : Fin 3) (k : ℕ) :=
  a.support.filter fun s => d ≤ (entries s).card ∧ large i k s ∧ ¬ large i (k+1) s

private theorem fixed {E : Finset (G × G)} {t : Slat (G × G)}
    (hs : s.len = d+1) (hk : d+2 < 2*k) (hn : ¬ large i (k+1) s)
    (hE : E ⊆ entries s) (hcard : k ≤ E.card) (hp : ∀ x ∈ E, ∀ y ∈ E, same i x y)
    (ht : s.Touches t) (hl : large i k t.core) : E ⊆ entries t := by
  have h := translate hl t.head
  rw [tag_core] at h
  obtain ⟨F, hF, hf, he⟩ := h
  have hsub : F ⊆ entries s := fun _ h => mem_entries.mpr (vertex_up ht (mem_entries.mp (hF h)))
  have hu := (Finset.card_le_card (Finset.union_subset hE hsub)).trans (entries_le s)
  have := Finset.card_union_add_card_inter E F
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (E ∩ F).card by omega)
  obtain ⟨hy, hy'⟩ := Finset.mem_inter.mp hy
  intro x hx
  by_cases hm : x ∈ F
  · exact hF hm
  exact False.elim (hn ⟨insert x F, Finset.insert_subset (hE hx) hsub,
    by rw [Finset.card_insert_of_notMem hm]; omega, Sharp.coset i F x he ⟨y, hy', hp x hx y hy⟩⟩)

private theorem local_bound (hk : d+2 < 2*k) (ha : a ∈ Graded (G × G) (d+1))
    (hr : ∀ s ∈ a.support, d ≤ (entries s).card → d+2 ≤ (entries s).card + e)
    (hs : s ∈ level d a i k) :
    ∃ T : Finset (Slat G), T.card ≤ d+2+e-k ∧
      ∀ t, s.Touches t → large i k t.core → t.core.map (proj G i) ∈ T := by
  obtain ⟨hs, hc, ⟨E, hE, hcard, hp⟩, hn⟩ := Finset.mem_filter.mp hs
  have hl := ((Finsupp.mem_supported _ _).mp ha hs).1
  obtain ⟨T, ht, h⟩ := retaining s E hE
  have := hr s hs hc
  refine ⟨T.image (fun t => t.core.map (proj G i)), Finset.card_image_le.trans (by omega),
    fun t hst hg => ?_⟩
  exact Finset.mem_image.mpr ⟨t, h t hst (fixed hl hk hn hE hcard hp hst hg), rfl⟩

private theorem low_endpoint (hk : 2 ≤ k) (hd : k < d)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    {u : Slat (G × G)} (hu : d ≤ (entries u).card) (hl : large i k u)
    (hn : ¬ large i (k+1) u) : bd a u = 0 := by
  have vanish (j : Fin 3) : push (inc G j) z u = 0 := by
    by_contra h
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
      (f := Slat.map (inc G j)) (s := z) (Finsupp.mem_support_iff.mpr h))
    have he := ((large_inc i j hk r).mp hl).1
    subst j
    exact hn ⟨_, Finset.Subset.refl _, hd.trans_le hu, fun _ hx _ hy => on_inc i r hx hy⟩
  change bd a = push (inc G 0) z - push (inc G 1) z - push (inc G 2) z at ea
  rw [ea, Finsupp.sub_apply, Finsupp.sub_apply, vanish, vanish, vanish, sub_zero, sub_zero]

private theorem lower_face (hk : 2 ≤ k) (hd : k < d)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    {r : Slat G} (hr : d ≤ (entries r).card)
    (ht : push (proj G i) ((bd (a.filter (large i (k+1)))).filter
      (fun t => ¬large i (k+1) t)) r ≠ 0) :
    ∃ s ∈ level d a i k, ∃ t, s.Touches t ∧ large i k t.core ∧ t.core.map (proj G i) = r := by
  let P := large (G := G) i (k+1)
  let b := a.filter P
  let c := a.filter (fun t => ¬ P t)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := Slat.map (proj G i)) (s := (bd b).filter (fun t => ¬P t))
      (Finsupp.mem_support_iff.mpr ht))
  clear ht
  rw [entries_map] at hr
  have high := hr.trans Finset.card_image_le
  rw [Finsupp.support_filter] at hu
  obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hu
  have hl : large i k u := by
    obtain ⟨s, hs, t, ht, rfl⟩ := face_of_boundary (Finsupp.mem_support_iff.mp hb)
    unfold b at hs
    rw [Finsupp.support_filter] at hs
    exact face_down ht (Finset.mem_filter.mp hs).2
  have e := low_endpoint hk hd ea high hl hn
  have hbc : b+c = a := Finsupp.filter_add_filter_not a P
  rw [← hbc, map_add, Finsupp.add_apply] at e
  have hc : bd c u ≠ 0 := by
    intro h
    rw [h, add_zero] at e
    exact Finsupp.mem_support_iff.mp hb e
  obtain ⟨s, hs, t, ht, rfl⟩ := face_of_boundary hc
  unfold c at hs
  rw [Finsupp.support_filter] at hs
  obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hs
  exact ⟨s, Finset.mem_filter.mpr ⟨hs, high.trans (LowTarget.of_touches ht).1,
    face_up ht hl, hp⟩, t, ht, hl, rfl⟩


/-- A local filling test at any layer above the middle but below d. -/
theorem thin (hk : 2 ≤ k) (hm : d+2 < 2*k) (hd : k < d)
    (hw : Width G d w) (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hr : ∀ s ∈ a.support, d ≤ (entries s).card → d+2 ≤ (entries s).card + e)
    (hc : (level d a i k).card * (d+2+e-k) < w) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧ v.support.card ≤ cost d z.support.card a.support.card := by
  let b := a.filter (large i (k+1))
  have hs : b.support ⊆ a.support := by
    unfold b
    rw [Finsupp.support_filter]
    exact Finset.filter_subset _ _
  have hb : b ∈ Graded (G × G) (d+1) := (Finsupp.mem_supported _ _).mpr
    (fun _ hx => (Finsupp.mem_supported _ _).mp ha (hs hx))
  let p := proj G i
  let y := push p b
  let v := if i = 0 then y else -y
  have hy : y ∈ Graded G (d+1) := push_graded _ hb
  have cy : y.support.card ≤ a.support.card :=
    (Cone.map_bound (Slat.map p) b).trans (Finset.card_le_card hs)
  have hv : v ∈ Graded G (d+1) ∧ v.support.card ≤ a.support.card := by
    unfold v
    split
    · exact ⟨hy, cy⟩
    · exact ⟨(Graded G _).neg_mem hy, by rwa [Finsupp.support_neg]⟩
  let r := push p ((bd b).filter (fun t => ¬large i (k+1) t))
  have he : bd y = (if i = 0 then z.filter (Diagonal.count (k+1))
      else -(z.filter (Diagonal.count (k+1)))) + r := by
    have e := congrArg (push p) (Finsupp.filter_add_filter_not (bd b) (large i (k+1)))
    rw [map_add, show (bd b).filter (large i (k+1)) = _ from high_faces a i (k+1),
      show push p ((bd a).filter (large i (k+1))) = _ from take_high i (by omega) ea] at e
    exact (bd_push p b).trans e.symm
  choose! T hT hmem using
    (fun s (hs : s ∈ level d a i k) => local_bound hm ha hr hs)
  refine finish hw hz hv.1 hv.2 (lt_of_le_of_lt ?_ hc)
  refine (Finset.card_le_card ?_).trans (Finset.card_biUnion_le_card_mul _ T _ hT)
  intro t ht
  obtain ⟨ht, ht'⟩ := Finset.mem_filter.mp ht
  have hn : r t ≠ 0 := by
    intro hrt
    have hcount : Diagonal.count (k+1) t := hd.trans_le ht'
    apply Finsupp.mem_support_iff.mp ht
    unfold v
    split <;> rename_i h0 <;>
      simp only [map_neg, he, h0, ite_true, ite_false, Finsupp.neg_apply, Finsupp.sub_apply,
        Finsupp.add_apply, Finsupp.filter_apply_pos _ _ hcount, hrt, add_zero, neg_neg, sub_self]
  obtain ⟨s, hs, u, hu, hl, hmap⟩ := lower_face hk hd ea ht' hn
  exact Finset.mem_biUnion.mpr ⟨s, hs, hmap ▸ hmem s hs u hu hl⟩


private def bucket (a : Chain (G × G)) (q : ℕ) (i : Fin 3) (j : Fin (q-1)) :=
  if j.val = 0 then TopLayer.mixedLayer a i (2*q)
  else level (2*q) a i (2*q-j.val)

private def weight (q e : ℕ) (j : Fin (q-1)) :=
  if j.val = 0 then q+2 else q / (j.val+2+e) + 1

/-- Each of the three colors requires q+2 terms at the top and, for
3 ≤ r ≤ q, at least ⌈(q+1)/(r+e)⌉ more at distance r from the maximum. -/
def bound (q e : ℕ) := 3 * ∑ j : Fin (q-1), weight q e j

private theorem budget (hq : 2 ≤ q) (ha : a ∈ Graded (G × G) (2*q+1))
    (h : ∀ i j, weight q e j ≤ (bucket a q i j).card) : bound q e ≤ a.support.card := by
  let T (i : Fin 3) := Finset.univ.biUnion (bucket a q i)
  have facts (i : Fin 3) (j : Fin (q-1)) (s) (hs : s ∈ bucket a q i j) :
      s ∈ a.support ∧ large i (2*q-j.val) s ∧
        (j.val ≠ 0 → ¬ large i (2*q-j.val+1) s) := by
    unfold bucket at hs
    split at hs
    · rename_i h
      rw [h, Nat.sub_zero]
      exact ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.1, fun hn => (hn rfl).elim⟩
    obtain ⟨hs, _, hl, hn⟩ := Finset.mem_filter.mp hs
    exact ⟨hs, hl, fun _ => hn⟩
  have count (i : Fin 3) : (∑ j : Fin (q-1), weight q e j) ≤ (T i).card := by
    have dis : (↑(Finset.univ : Finset (Fin (q-1))) : Set _).PairwiseDisjoint (bucket a q i) := by
      intro j _ k _ hne
      refine Finset.disjoint_left.mpr ?_
      intro s hs ht
      obtain ⟨_, hl, hn⟩ := facts i j s hs
      obtain ⟨_, hl', hn'⟩ := facts i k s ht
      rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun he => hne (Fin.ext he)) with he | he
      · exact hn' (by omega) (smaller hl (by omega))
      · exact hn (by omega) (smaller hl' (by omega))
    unfold T
    rw [Finset.card_biUnion dis]
    exact Finset.sum_le_sum (fun j _ => h i j)
  have facts' (i) (s) (hs : s ∈ T i) : s ∈ a.support ∧ large i (q+2) s := by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨hs, hl, _⟩ := facts i j s hj
    exact ⟨hs, smaller hl (by omega)⟩
  have dis : (↑(Finset.univ : Finset (Fin 3)) : Set _).PairwiseDisjoint T := by
    intro i _ j _ hne
    refine Finset.disjoint_left.mpr ?_
    intro s hs ht
    obtain ⟨hs, hl⟩ := facts' i s hs
    exact hne (unique_direction ((Finsupp.mem_supported _ _).mp ha hs).1 hl (facts' j s ht).2)
  have sub : Finset.univ.biUnion T ⊆ a.support := by
    intro s hs
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
    exact (facts' i s hi).1
  refine le_trans ?_ (Finset.card_le_card sub)
  rw [Finset.card_biUnion dis]
  have hk := Finset.sum_le_sum (s := Finset.univ) (fun i _ => count i)
  simpa only [bound, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hk

/-- The parameter e bounds the number of repeated entries in any tuple
with at least 2q distinct vertices. It is always at most two. -/
theorem fill (hq : 2 ≤ q) (hz : z ∈ Cycle G (2*q)) (ha : a ∈ Graded (G × G) (2*q+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hr : ∀ s ∈ a.support, 2*q ≤ (entries s).card → 2*q+2 ≤ (entries s).card + e)
    (hc : a.support.card < bound q e) :
    ∃ v ∈ Graded G (2*q+1), bd v = z ∧ v.support.card ≤ a.support.card +
      (z.support.card + a.support.card * (2*q+2)) * Degenerate.price (2*q) := by
  by_contra hn
  apply hc.not_ge
  refine budget hq ha ?_
  intro i j
  unfold weight bucket
  split
  · by_contra h
    apply hn
    refine Sharp.fill_pure (i := i) (by omega) hz ha ea ?_
    intro s hs hl
    by_contra hm
    exact h (TopLayer.thick hq ha ea hs hl hm)
  · rename_i hj
    apply Nat.div_lt_iff_lt_mul (by omega : 0 < j.val+2+e) |>.mpr
    by_contra! h
    have hh : (level (2*q) a i (2*q-j.val)).card * (2*q+2+e-(2*q-j.val)) < q+1 := by
      rw [show 2*q+2+e-(2*q-j.val) = j.val+2+e by omega]
      exact Nat.lt_succ_of_le h
    exact hn (thin (by omega) (by omega) (by omega) (Seven.width G hq) hz ha ea hr hh)

/-- The unrestricted estimate uses e = 2. -/
theorem general (hq : 2 ≤ q) (hz : z ∈ Cycle G (2*q)) (ha : a ∈ Graded (G × G) (2*q+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : a.support.card < bound q 2) :
    ∃ v ∈ Graded G (2*q+1), bd v = z ∧ v.support.card ≤ a.support.card +
      (z.support.card + a.support.card * (2*q+2)) * Degenerate.price (2*q) :=
  fill hq hz ha ea (fun _ _ h => Nat.add_le_add_right h _) hc

/-- If every witness tuple has distinct entries, there is no loss. -/
theorem clean (hq : 2 ≤ q) (hz : z ∈ Cycle G (2*q)) (ha : a ∈ Graded (G × G) (2*q+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hr : ∀ s ∈ a.support, 2*q+1 < (entries s).card)
    (hc : a.support.card < bound q 0) :
    ∃ v ∈ Graded G (2*q+1), bd v = z ∧ v.support.card ≤ a.support.card +
      (z.support.card + a.support.card * (2*q+2)) * Degenerate.price (2*q) :=
  fill hq hz ha ea (fun s hs _ => hr s hs) hc

#print axioms retaining
#print axioms thin
#print axioms fill
#print axioms general
#print axioms clean

end SixPoint.Harmonic
