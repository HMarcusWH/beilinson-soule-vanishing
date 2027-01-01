import PureCut

/-!
# Cutting a diagonal witness at a full projected face

A cut at an arbitrary coset size only needs to be respected by those
deletions whose projection has distinct vertices. Every other projected
face belongs to the repeated-vertex error. In particular any obstruction
to the cut must itself have distinct vertices.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.SmallBudget SixPoint.MixedFaces WeightProof
open scoped Classical

namespace SixPoint.FullFaces

variable {G : Type} [Group G] {d k : ℕ} {a : Chain (G × G)} {z : Chain G} {i : Fin 3}

/-- A deletion crossing the cut that still has distinct projected vertices. -/
def crossing (d k : ℕ) (i : Fin 3) (s : Slat (G × G)) : Prop :=
  large i k s ∧ ∃ t, s.Touches t ∧ ¬ large i k t.core ∧ d < (entries (t.core.map (proj G i))).card

theorem high_faces (a : Chain (G × G)) (i : Fin 3) (k : ℕ) :
    (bd (a.filter (large i k))).filter (large i k) = (bd a).filter (large i k) := by
  let P := large (G := G) i k
  let b := a.filter P
  let c := a.filter (fun t => ¬ P t)
  have he : b + c = a := Finsupp.filter_add_filter_not a P
  have hc : (bd c).filter P = 0 := by
    refine (Finsupp.filter_eq_zero_iff _ _).mpr ?_
    intro t ht
    by_contra hn
    obtain ⟨s, hs, u, hu, rfl⟩ := face_of_boundary hn
    unfold c at hs
    rw [Finsupp.support_filter] at hs
    exact (Finset.mem_filter.mp hs).2 (face_up hu ht)
  change (bd b).filter P = (bd a).filter P
  rw [← he, map_add, Finsupp.filter_add, hc, add_zero]

theorem take_high (i : Fin 3) (hk : 2 ≤ k)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z) :
    push (proj G i) ((bd a).filter (large i k)) =
      if i = 0 then z.filter (Diagonal.count k) else -(z.filter (Diagonal.count k)) := by
  have aux (j : Fin 3) : (push (inc G j) z).filter (large i k) =
      if i = j then push (inc G j) (z.filter (Diagonal.count k)) else 0 := by
    have hh := cut_inc (fun _ => True) i j hk z
    rwa [(Finsupp.filter_eq_self_iff (fun _ => True) _).mpr (fun _ _ => trivial),
      (Finsupp.filter_eq_self_iff (fun _ => True) _).mpr (fun _ _ => trivial)] at hh
  change bd a = push (inc G 0) z - push (inc G 1) z - push (inc G 2) z at ea
  rw [ea, Finsupp.filter_sub, Finsupp.filter_sub, aux 0, aux 1, aux 2]
  fin_cases i <;> simp [push_push, retract, push_id]

/-- Every gap in the full projected faces yields a filling, without any
restriction on how many repeated tuples cross the cut. -/
theorem fill (hk : 2 ≤ k) (hd : k ≤ d+1) (hz : z ∈ Cycle G d)
    (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hp : ∀ s ∈ a.support, ¬ crossing d k i s) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧ v.support.card ≤ a.support.card +
      (z.support.card + a.support.card * (d+2)) * Degenerate.price d := by
  let b := a.filter (large i k)
  have hs : b.support ⊆ a.support := by
    unfold b
    rw [Finsupp.support_filter]
    exact Finset.filter_subset _ _
  have hb : b ∈ Graded (G × G) (d+1) := (Finsupp.mem_supported _ _).mpr
    (fun _ hx => (Finsupp.mem_supported _ _).mp ha (hs hx))
  let p := proj G i
  let w := push p b
  let v := if i = 0 then w else -w
  have hw : w ∈ Graded G (d+1) := push_graded _ hb
  have cw : w.support.card ≤ a.support.card :=
    (Cone.map_bound (Slat.map p) b).trans (Finset.card_le_card hs)
  have hv : v ∈ Graded G (d+1) ∧ v.support.card ≤ a.support.card := by
    unfold v
    split
    · exact ⟨hw, cw⟩
    · exact ⟨(Graded G _).neg_mem hw, by rwa [Finsupp.support_neg]⟩
  let u := z - bd v
  have hu : u ∈ Cycle G d :=
    (Cycle G _).sub_mem hz (boundary_le ⟨v, hv.1, rfl⟩)
  have cu : u.support.card ≤ z.support.card + a.support.card * (d+2) := by
    refine (Cone.sub_bound z (bd v)).trans (Nat.add_le_add (le_refl _) ?_)
    rw [bd_eq]
    exact (Cone.map_bound core _).trans ((Cone.raw_bound (graded_le hv.1)).trans
      (Nat.mul_le_mul_right _ hv.2))
  let r := push p ((bd b).filter (fun t => ¬large i k t))
  have hr (t) (ht : t ∈ r.support) : (entries t).card ≤ d := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
      (f := Slat.map p) (s := (bd b).filter (fun u => ¬large i k u)) ht)
    rw [Finsupp.support_filter] at hq
    obtain ⟨hq, hn⟩ := Finset.mem_filter.mp hq
    obtain ⟨s, h, v, hv, rfl⟩ := face_of_boundary (Finsupp.mem_support_iff.mp hq)
    unfold b at h
    rw [Finsupp.support_filter] at h
    exact le_of_not_gt fun hg => hp s (Finset.mem_filter.mp h).1
      ⟨(Finset.mem_filter.mp h).2, v, hv, hn, hg⟩
  have he : bd w = (if i = 0 then z.filter (Diagonal.count k)
      else -(z.filter (Diagonal.count k))) + r := by
    have e := congrArg (push p) (Finsupp.filter_add_filter_not (bd b) (large i k))
    rw [map_add, show (bd b).filter (large i k) = _ from high_faces a i k,
      show push p ((bd a).filter (large i k)) = _ from take_high i hk ea] at e
    exact (bd_push p b).trans e.symm
  have rep (t : Slat G) (ht : t ∈ u.support) : (entries t).card ≤ d := by
    by_contra! h
    have hrt : r t = 0 := by
      by_contra hne
      exact h.not_ge (hr _ (Finsupp.mem_support_iff.mpr hne))
    have hcount : Diagonal.count k t := hd.trans h
    apply Finsupp.mem_support_iff.mp ht
    unfold u v
    split <;> rename_i h0 <;>
      simp only [map_neg, he, h0, ite_true, ite_false, Finsupp.neg_apply, Finsupp.sub_apply,
        Finsupp.add_apply, Finsupp.filter_apply_pos _ _ hcount, hrt, add_zero, neg_neg, sub_self]
  obtain ⟨v', hv', ev', cv'⟩ := Degenerate.fill hu rep
  refine ⟨v'+v, (Graded G _).add_mem hv' hv.1, ?_, ?_⟩
  · rw [map_add, ev', show u = z - bd v from rfl, sub_add_cancel]
  · rw [add_comm]
    exact (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hv.2 (cv'.trans (Nat.mul_le_mul_right _ cu))))


variable {s : Slat (G × G)} {j : Fin 3}

theorem maximum (hc : crossing d k i s) : ¬ large i (k+1) s := by
  obtain ⟨_, _, ht, hn, _⟩ := hc
  exact fun h => hn (face_down ht h)

/-- The lost vertex is absent from the face, so the simplex itself has
at least two more vertices than the target degree. -/
theorem full (hc : crossing d k i s) : d+2 ≤ (entries s).card := by
  obtain ⟨⟨E, hE, hk, hs⟩, t, ht, hn, hc⟩ := hc
  have he : ¬ entries s ⊆ entries t := by
    intro h
    exact hn (translate (s := t) ⟨E, hE.trans h, hk, hs⟩ t.head⁻¹)
  have hl : (entries t).card < (entries s).card := Finset.card_lt_card
    ⟨fun _ h => mem_entries.mpr (vertex_up ht (mem_entries.mp h)), he⟩
  rw [entries_map] at hc
  have ht' := hc.trans_le Finset.card_image_le
  rw [core, tag, entries_map] at ht'
  exact Nat.succ_le_succ (ht'.trans_le Finset.card_image_le) |>.trans hl

theorem unused (hc : crossing d k i s) (hk : 3 ≤ k) (hd : k ≤ d) (j : Fin 3) :
    s ∉ PureCut.sources a j := by
  intro h
  have e := PureCut.source_color h (smaller hc.1 hk)
  subst j
  obtain ⟨_, _, _, t, _, ht, he⟩ := Finset.mem_filter.mp h
  obtain ⟨x, hx⟩ := missing ht
  have hs : entries s ⊆ insert x (entries t) := fun y hy =>
    Finset.mem_insert.mpr ((hx y (mem_entries.mp hy)).imp_right mem_entries.mpr)
  have hcard := (full hc).trans ((Finset.card_le_card hs).trans (Finset.card_insert_le ..))
  apply maximum hc
  exact ⟨entries t, fun _ h' => mem_entries.mpr (vertex_up ht (mem_entries.mp h')),
    by omega, pure_face he⟩

/-- If the projection kills the other direction, no three vertices can
lie in one coset in that direction. This separates the two factor cuts. -/
theorem exclude (hs : s.len = d+1) (hc : crossing d k i s)
    (hj : ∀ x y : G × G, same j x y → proj G i x = proj G i y) : ¬ large j 3 s := by
  intro h
  obtain ⟨_, t, ht, _, hf⟩ := hc
  obtain ⟨E, hE, hk, he⟩ := face_down (k := 2) ht h
  have hl := entries_le t.core
  rw [len_core, Nat.succ.inj (ht.len.symm.trans hs)] at hl
  rw [entries_map] at hf
  have hinj := Finset.card_image_iff.mp
    (le_antisymm Finset.card_image_le (hl.trans hf))
  have small : E.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy =>
    hinj (hE hx) (hE hy) (hj x y (he x hx y hy)))
  omega

/-- An obstruction at every size requires at least two separate families
of simplices giving no source, of size d-2 each. -/
theorem many_mixed (hd : 3 ≤ d) (ha : a ∈ Graded (G × G) (d+1))
    (h : ∀ i k, 3 ≤ k → k ≤ d → ∃ s ∈ a.support, crossing d k i s) :
    2*(d-2) ≤ (a.support.filter fun s => d+2 ≤ (entries s).card ∧
      ∀ j, mixed j s ∧ s ∉ PureCut.sources a j).card := by
  let T := a.support.filter fun s => d+2 ≤ (entries s).card ∧
    ∀ j, mixed j s ∧ s ∉ PureCut.sources a j
  let c (b : Bool) : Fin 3 := if b then 1 else 2
  have hit (x : Bool × Fin (d-2)) : ∃ t : ↥T, crossing d (x.2.val+3) (c x.1) t.val := by
    obtain ⟨s, hs, hc⟩ := h (c x.1) (x.2.val+3) (by omega) (by omega)
    refine ⟨⟨s, Finset.mem_filter.mpr ⟨hs, full hc, fun j =>
      ⟨?_, unused hc (by omega) (by omega) j⟩⟩⟩, hc⟩
    intro hp
    by_cases hj : c x.1 = j
    · subst j
      exact maximum hc ⟨entries s, Finset.Subset.refl _, (by omega : x.2.val+3+1 ≤ d+2) |>.trans
        (full hc), hp⟩
    obtain ⟨E, hE, hk, hs⟩ := hc.1
    have : E.card ≤ 1 := Finset.card_le_one.mpr (fun u hu v hv =>
      meet hj (hs u hu v hv) (hp u (hE hu) v (hE hv)))
    omega
  choose f hf using hit
  have inj : Function.Injective f := by
    intro x y he
    have hy := hf y
    rw [← he] at hy
    have hlen : (f x).val.len = d+1 := ((Finsupp.mem_supported _ _).mp ha
      (Finset.mem_filter.mp (f x).property).1).1
    have eb : x.1 = y.1 := by
      by_contra hn
      refine exclude (j := c y.1) hlen (hf x) ?_ (smaller hy.1 (by omega))
      intro u v
      cases hx : x.1 <;> cases hy' : y.1 <;>
        simp [hx, hy', c, same, proj] at hn ⊢
    rw [← eb] at hy
    refine Prod.ext eb (Fin.ext ?_)
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact maximum (hf x) (smaller hy.1 (by omega))
    · exact maximum hy (smaller (hf x).1 (by omega))
  have hb := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe] at hb

theorem many_unused (hd : 3 ≤ d) (ha : a ∈ Graded (G × G) (d+1))
    (h : ∀ i k, 3 ≤ k → k ≤ d → ∃ s ∈ a.support, crossing d k i s) :
    2*(d-2) ≤ (a.support.filter fun s => ∀ j, s ∉ PureCut.sources a j).card := by
  refine (many_mixed hd ha h).trans (Finset.card_le_card ?_)
  intro s hs
  obtain ⟨hs, _, hm⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hs, fun j => (hm j).2⟩

#print axioms high_faces
#print axioms take_high
#print axioms fill
#print axioms maximum
#print axioms full
#print axioms unused
#print axioms exclude
#print axioms many_mixed
#print axioms many_unused

end SixPoint.FullFaces
