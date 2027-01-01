import LowTarget

/-!
# Removing the pure part of a diagonal witness

For a fixed direction, project all simplices entirely in one right coset
to the original group. Subtract their signed boundary from the target.
When there are no constant target terms, the coefficient of every remaining
term can be read directly in the corresponding copy of the mixed boundary.
This reduction applies to arbitrary witness sizes.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.SmallBudget SixPoint.MixedFaces WeightProof
open scoped Classical

namespace SixPoint.PureCut

variable {G : Type} [Group G] {d : ℕ} {a : Chain (G × G)} {z : Chain G} {i j : Fin 3}

/-- Terms that could supply a face in the chosen direction. -/
def sources (a : Chain (G × G)) (i : Fin 3) : Finset (Slat (G × G)) :=
  a.support.filter (fun s => large i 3 s ∧ mixed i s ∧
    ∃ (t : Slat (G × G)) (r : Slat G), s.Touches t ∧ t.core = r.map (inc G i))

/-- The subchain already in the selected subgroup. -/
def part (a : Chain (G × G)) (i : Fin 3) := a.filter (fun s => ¬ mixed i s)

private theorem mem_labels {X : Type} {v : Chain X} {x : X} (hx : x ∈ labels v) :
    ∃ s ∈ v.support, x ∈ entries s := Finset.mem_biUnion.mp hx

private theorem pure_on (ha : a ∈ Graded (G × G) (d+1)) (i : Fin 3) :
    push (inc G i) (push (proj G i) (part a i)) = part a i := by
  rw [push_push]
  apply send_fixed
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_labels hx
  unfold part at hs
  rw [Finsupp.support_filter] at hs
  obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hs
  have h := not_not.mp hp
  have he := h x hxs s.head (mem_entries.mpr (vertex_head s))
  have h1 : s.head = 1 := ((Finsupp.mem_supported _ _).mp ha hs).2
  rw [h1] at he
  fin_cases i <;> simp [same, inc, proj, diag] at he ⊢ <;> grind

private theorem coeff
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (i : Fin 3) (r : Slat G)
    (hz : (∀ t ∈ z.support, 3 ≤ (entries t).card) ∨ 3 ≤ (entries r).card) :
    bd a (r.map (inc G i)) = if i = 0 then z r else -(z r) := by
  have eq (j : Fin 3) : push (inc G j) z (r.map (inc G i)) =
      if i = j then z r else 0 := by
    split
    · subst j
      exact exact_entry _ (proj G i) (fun x => DFunLike.congr_fun (retract i) x) _ _
    · rename_i hne
      by_contra hn
      have hm : r.map (inc G i) ∈ (z.mapDomain (Slat.map (inc G j))).support :=
        Finsupp.mem_support_iff.mpr hn
      obtain ⟨t, ht, he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
      rcases hz with hz | hr
      · have hl := (large_inc j j (by decide : 2 ≤ 3) t).mpr ⟨rfl, hz t ht⟩
        rw [he] at hl
        exact hne ((large_inc j i (by decide : 2 ≤ 3) r).mp hl).1.symm
      have hl := (large_inc i i (by decide : 2 ≤ 3) r).mpr ⟨rfl, hr⟩
      rw [← he] at hl
      exact hne ((large_inc i j (by decide : 2 ≤ 3) t).mp hl).1
  change bd a = push (inc G 0) z - push (inc G 1) z - push (inc G 2) z at ea
  rw [ea, Finsupp.sub_apply, Finsupp.sub_apply, eq 0, eq 1, eq 2]
  fin_cases i <;> simp

/-- Only one direction can use a given source. -/
theorem source_color {s : Slat (G × G)} (hs : s ∈ sources a i)
    (hl : large j 3 s) : j = i := by
  obtain ⟨_, _, _, _, _, ht, he⟩ := Finset.mem_filter.mp hs
  exact direction hl ht he

private theorem from_mixed (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (i : Fin 3) (r : Slat G)
    (hz : (∀ t ∈ z.support, 3 ≤ (entries t).card) ∨ 3 ≤ (entries r).card) :
    bd (a - part a i) (r.map (inc G i)) =
      (if i = 0 then z r else -(z r)) - bd (push (proj G i) (part a i)) r := by
  have e := congrArg bd (pure_on ha i)
  rw [bd_push] at e
  rw [map_sub, Finsupp.sub_apply, coeff ea i r hz, ← e,
    exact_entry _ (proj G i) (fun x => DFunLike.congr_fun (retract i) x)]

/-- Mixing in a large direction prevents purity in every other direction. -/
theorem mixed_all {s : Slat (G × G)} (hl : large j 4 s) (hm : mixed j s)
    (i : Fin 3) : mixed i s := by
  by_cases h : j = i
  · exact h ▸ hm
  obtain ⟨E, hE, hk, hs⟩ := hl
  intro hp
  have he : E.card ≤ 1 := Finset.card_le_one.mpr
    (fun x hx y hy => meet h (hs x hx y hy) (hp x (hE hx) y (hE hy)))
  omega

private theorem reduce_aux (ha : a ∈ Graded (G × G) (d+1))
    (P : Slat G → Prop) [DecidablePred P]
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (i : Fin 3) (hi : ∀ r, P r → ¬ 3 ≤ (entries r).card →
      (∀ t ∈ z.support, 3 ≤ (entries t).card) ∧
      ∀ u ∈ a.support, ¬ mixed i u → (entries u).card ≤ 3 →
      ∀ s ∈ a.support, mixed i s → (entries s).card ≤ 3 → ∃ j, large j 3 s) :
    ∃ v ∈ Graded G (d+1), v.support.card ≤ (part a i).support.card ∧
      ((z - bd v).support.filter P).card ≤ (sources a i).card := by
  have hpart (u) (hu : u ∈ (part a i).support) : u ∈ a.support ∧ ¬mixed i u := by
    unfold part at hu
    rw [Finsupp.support_filter] at hu
    exact Finset.mem_filter.mp hu
  let p := push (proj G i) (part a i)
  have hp : p ∈ Graded G (d+1) :=
    push_graded _ ((Finsupp.mem_supported _ _).mpr
      (fun u hu => (Finsupp.mem_supported _ _).mp ha (hpart u hu).1))
  have cp : p.support.card ≤ (part a i).support.card :=
    Cone.map_bound (Slat.map (proj G i)) _
  let v := if i = 0 then p else -p
  have hv : v ∈ Graded G (d+1) ∧ v.support.card ≤ (part a i).support.card := by
    unfold v
    split
    · exact ⟨hp, cp⟩
    · exact ⟨(Graded G _).neg_mem hp, by rwa [Finsupp.support_neg]⟩
  refine ⟨v, hv.1, hv.2, ?_⟩
  have hit (r : ↥((z - bd v).support.filter P)) : ∃ s : ↥(sources a i), ∃ t,
      s.val.Touches t ∧ t.core = r.val.map (inc G i) := by
    obtain ⟨hr, hrp⟩ := Finset.mem_filter.mp r.property
    have hz : (∀ t ∈ z.support, 3 ≤ (entries t).card) ∨ 3 ≤ (entries r.val).card :=
      or_iff_not_imp_right.mpr fun hn => (hi r.val hrp hn).1
    have hn : bd (a - part a i) (r.val.map (inc G i)) ≠ 0 := by
      have e : bd (a - part a i) (r.val.map (inc G i)) =
          if i = 0 then (z - bd v) r.val else -((z - bd v) r.val) := by
        rw [from_mixed ha ea i r.val hz]
        unfold v p
        split <;> simp only [map_neg, Finsupp.sub_apply, Finsupp.neg_apply]
        abel
      rw [e]
      split
      · exact Finsupp.mem_support_iff.mp hr
      · exact neg_ne_zero.mpr (Finsupp.mem_support_iff.mp hr)
    obtain ⟨s, hs, t, ht, et⟩ := face_of_boundary hn
    have hs' : s ∈ a.support ∧ mixed i s := by
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply, part, Finsupp.filter_apply] at hs
      split at hs
      · simp at hs
      · rename_i h
        exact ⟨Finsupp.mem_support_iff.mpr (by simpa using hs), not_not.mp h⟩
    have hl : large i 3 s := by
      by_cases he : 3 ≤ (entries r.val).card
      · apply face_up ht
        rw [et]
        exact (large_inc i i (by decide : 2 ≤ 3) r.val).mpr ⟨rfl, he⟩
      obtain ⟨hz', hi'⟩ := hi r.val hrp he
      have low : (entries (r.val.map (inc G i))).card + 1 ≤ 3 := by
        rw [entries_map]
        have := Finset.card_image_le (s := entries r.val) (f := inc G i)
        omega
      have hb : bd (part a i) (r.val.map (inc G i)) ≠ 0 := by
        intro hb
        have hzr : z r.val = 0 := Finsupp.notMem_support_iff.mp
          (fun h => he (hz' r.val h))
        rw [map_sub, Finsupp.sub_apply, coeff ea i r.val hz, hzr, hb, neg_zero, ite_self, sub_zero] at hn
        exact hn rfl
      obtain ⟨u, hu, w, hw, ew⟩ := face_of_boundary hb
      obtain ⟨hua, hup⟩ := hpart u hu
      have hc := (LowTarget.of_touches hw).2
      have ht' := (LowTarget.of_touches ht).2
      rw [ew] at hc
      rw [et] at ht'
      obtain ⟨j, hj⟩ := hi' u hua hup (hc.trans low) s hs'.1 hs'.2 (ht'.trans low)
      exact direction hj ht et ▸ hj
    exact ⟨⟨s, Finset.mem_filter.mpr ⟨hs'.1, hl, hs'.2, t, r.val, ht, et⟩⟩, t, ht, et⟩
  choose f t hf ef using hit
  have inj : Function.Injective f := by
    intro x y he
    have hy := hf y
    rw [← he] at hy
    obtain ⟨_, hl, hm, _⟩ := Finset.mem_filter.mp (f x).property
    exact Subtype.ext (unique_copy hl hm (hf x) hy (ef x) (ef y))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

/-- The part with at least three vertices admits the same count
without any assumptions on the rest of the target or witness. -/
theorem reduce_high {k : ℕ} (hk : 3 ≤ k) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (i : Fin 3) :
    ∃ v ∈ Graded G (d+1), v.support.card ≤ (part a i).support.card ∧
      ((z - bd v).support.filter (Diagonal.count k)).card ≤ (sources a i).card :=
  reduce_aux ha _ ea i fun _ hr hn => (hn (hk.trans hr)).elim

/-- After subtracting the pure contribution, count the remaining terms by
the mixed simplices that can supply them. For an empty pure part, the
lower bound on target size already forces all sources into this count. -/
theorem reduce (ha : a ∈ Graded (G × G) (d+1))
    (hz : ∀ t ∈ z.support, 3 ≤ (entries t).card)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (i : Fin 3) (hi : ∀ u ∈ a.support, ¬ mixed i u →
      ∀ s ∈ a.support, mixed i s → ∃ j, large j 3 s) :
    ∃ v ∈ Graded G (d+1), v.support.card ≤ (part a i).support.card ∧
      (z - bd v).support.card ≤ (sources a i).card := by
  simpa using reduce_aux ha (fun _ => True) ea i
    (fun _ _ _ => ⟨hz, fun u hu hp _ s hs hm _ => hi u hu hp s hs hm⟩)

/-- A face with at most two vertices would require both a pure and a
mixed simplex with at most three vertices. A single such term is harmless. -/
theorem reduce_large (ha : a ∈ Graded (G × G) (d+1))
    (hz : ∀ t ∈ z.support, 3 ≤ (entries t).card)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (i : Fin 3) (hi : (a.support.filter fun s => (entries s).card ≤ 3).card ≤ 1) :
    ∃ v ∈ Graded G (d+1), v.support.card ≤ (part a i).support.card ∧
      (z - bd v).support.card ≤ (sources a i).card := by
  have aux (u) (hu : u ∈ a.support) (hp : ¬mixed i u) (hc : (entries u).card ≤ 3)
      (s) (hs : s ∈ a.support) (hm : mixed i s) (hk : (entries s).card ≤ 3) :
      ∃ j, large j 3 s := by
    have e := Finset.card_le_one.mp hi u (Finset.mem_filter.mpr ⟨hu, hc⟩) s
      (Finset.mem_filter.mpr ⟨hs, hk⟩)
    exact (hp (e.symm ▸ hm)).elim
  simpa using reduce_aux ha (fun _ => True) ea i (fun _ _ _ => ⟨hz, aux⟩)

#print axioms source_color
#print axioms mixed_all
#print axioms reduce_high
#print axioms reduce
#print axioms reduce_large

end SixPoint.PureCut
