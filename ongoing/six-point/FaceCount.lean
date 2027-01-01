import Cone

/-!
A support lower bound for cycles containing a tuple with distinct entries.
Two different ordered tuples of the same length share at most two ordinary
deletion faces. Passing to representatives adds at most one exceptional
face per tuple, from the deletion of its head.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace SixPoint.FaceCount

variable {G : Type} {d : ℕ}

theorem shared {s t : Slat G} (hl : s.len = t.len) (hn : s ≠ t) :
    ∃ E : Finset (Slat G), E.card ≤ 2 ∧ ∀ u, s.Touches u → t.Touches u → u ∈ E := by
  induction s generalizing t with
  | tip a => exact ⟨∅, by simp, fun _ h => by cases h⟩
  | add a s ih =>
    cases t with
    | tip => simp [len] at hl
    | add b t =>
      have he := Nat.succ.inj hl
      by_cases hab : a = b
      · subst b
        have hne : s ≠ t := fun h => hn (congrArg (add a) h)
        have aux {x u : Slat G} (hx : 0 < x.len) (h : (add a x).Touches u)
            (hu : u.head = a) : ∃ v, x.Touches v ∧ u = add a v := by
          cases h with
          | first =>
            cases x with
            | tip => simp [len] at hx
            | add y v => exact ⟨v, .first y v, congrArg (fun z => add z v) hu⟩
          | second => simp [len] at hx
          | later _ h => exact ⟨_, h, rfl⟩
        have hd {x u : Slat G} (h : (add a x).Touches u) (hu : u.head ≠ a) :
            u = x := by
          cases h with
          | first => rfl
          | second | later => exact False.elim (hu rfl)
        by_cases hp : 0 < s.len
        · obtain ⟨E, hE, h⟩ := ih he hne
          refine ⟨E.image (add a), Finset.card_image_le.trans hE, fun u hs ht => ?_⟩
          by_cases hu : u.head = a
          · obtain ⟨v, hv, rfl⟩ := aux hp hs hu
            obtain ⟨w, hw, hw'⟩ := aux (he ▸ hp) ht hu
            rw [← (add.inj hw').2] at hw
            exact Finset.mem_image.mpr ⟨_, h v hv hw, rfl⟩
          exact (hne ((hd hs hu).symm.trans (hd ht hu))).elim
        · cases s with
          | add => simp [len] at hp
          | tip x =>
            refine ⟨{tip x, tip a}, (Finset.card_insert_le _ _).trans (by simp), ?_⟩
            intro u hs _
            cases hs with
            | first | second => simp
            | later _ h => cases h
      · refine ⟨{s, t}, (Finset.card_insert_le _ _).trans (by simp), ?_⟩
        have aux {x u : Slat G} {v : G} (h : (add v x).Touches u) :
            u = x ∨ u.head = v := by cases h <;> simp [head]
        intro u hs ht
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases aux hs with h | h
        · exact .inl h
        exact .inr ((aux ht).resolve_right (fun e => hab (h.symm.trans e)))

private theorem cone_apply (v : G) (x : Chain G) (s : Slat G) :
    cone v x (add v s) = x s :=
  Finsupp.mapDomain_apply_of_injective (f := add v) (fun _ _ h => (add.inj h).2) x s

private theorem raw_step {s : Slat G} (v : G) (h : 0 < s.len) :
    raw (one (add v s)) = one s - cone v (raw (one s)) := by
  rw [← cone_one, raw_cone, ε_one, aug_eq, ite_eq_right h.ne', Int.cast_zero, zero_smul, sub_zero]

theorem raw_distinct (s : Slat G) :
    (entries s).card ≤ s.len + 1 ∧ (s.len < (entries s).card → 0 < s.len →
      s.len+1 ≤ (raw (one s)).support.card) := by
  induction s with
  | tip a => simp [entries, len]
  | add v s ih =>
    rw [entries, len]
    have hi := Finset.card_insert_le v (entries s)
    refine ⟨hi.trans (Nat.succ_le_succ ih.1), fun hl _ => ?_⟩
    have hn : s.head ≠ v := by
      intro h
      have hv : v ∈ entries s := by
        rw [← h]
        cases s <;> simp [head, entries]
      rw [Finset.card_insert_of_mem hv] at hl
      exact hl.not_ge ih.1
    have hd : s.len < (entries s).card := by omega
    by_cases hp : 0 < s.len
    · let F := (raw (one s)).support
      have he (t : Slat G) : s ≠ add v t := fun h => hn (congrArg head h)
      have hsub : insert s (F.image (add v)) ⊆ (raw (one (add v s))).support := by
        intro u hu
        rw [raw_step v hp, Finsupp.mem_support_iff, Finsupp.sub_apply]
        rcases Finset.mem_insert.mp hu with hu | hu
        · subst u
          have hz : cone v (raw (one s)) s = 0 :=
            Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨t, h⟩; exact he t h.symm)
          rw [hz, sub_zero, one, Finsupp.single_eq_same]
          exact one_ne_zero
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
        rw [cone_apply, one, Finsupp.single_eq_of_ne (he t).symm, zero_sub, neg_ne_zero]
        exact Finsupp.mem_support_iff.mp ht
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by
        intro h
        obtain ⟨t, _, heq⟩ := Finset.mem_image.mp h
        exact he t heq.symm), Finset.card_image_of_injective _ (fun _ _ h => (add.inj h).2)] at hc
      exact (Nat.succ_le_succ (ih.2 hd hp)).trans hc
    · cases s with
      | add => simp [len] at hp
      | tip a =>
        change a ≠ v at hn
        have hne : tip a ≠ tip v := fun h => hn (tip.inj h)
        have hsub : {tip a, tip v} ⊆ (raw (one (add v (tip a)))).support := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · simp [raw_one, bord, aug, ofIntegral_apply, hne]
          rw [Finset.mem_singleton] at hu
          subst u
          simp [raw_one, bord, aug, ofIntegral_apply, Ne.symm hne]
        simpa only [Finset.card_pair hne, len] using Finset.card_le_card hsub

def front : Slat G → Slat G
  | tip a => tip a
  | add _ s => s

theorem meets {s u : Slat G} (h : u ∈ (raw (one s)).support) :
    s.Touches u := by
  rw [raw_one, Finsupp.mem_support_iff, ofIntegral_apply, Int.cast_ne_zero] at h
  exact touches_bord h

variable [Group G]

theorem ordinary {t u : Slat G} (h : 2 ≤ t.len) (ht : t.head = 1)
    (hu : u.head = 1) (hn : u ≠ (front t).core) :
    bd (one t) u = raw (one t) u := by
  cases t with
  | tip => simp [len] at h
  | add v t =>
    change v = 1 at ht
    subst v
    change u ≠ t.core at hn
    have hu' : u ≠ t := fun he => hn (he.trans (core_of_head (he ▸ hu)).symm)
    have hc (z : Chain G) : N (cone 1 z) = cone 1 z := by
      rw [expand z]
      simp only [map_sum, map_smul, cone_one, N_one, show ∀ a : Slat G, (add 1 a).core =
        add 1 a from fun _ => core_of_head rfl]
    rw [bd_eq, raw_step 1 (by simp only [len] at h; omega), map_sub, N_one, hc,
      Finsupp.sub_apply, Finsupp.sub_apply, one, one,
      Finsupp.single_eq_of_ne hn, Finsupp.single_eq_of_ne hu']

private theorem cover {z : Chain G} {s : Slat G} (hd : 2 ≤ d) (hz : z ∈ Cycle G d)
    (hs : s ∈ z.support) {u : Slat G} (hu : u ∈ (raw (one s)).support) (hn : u ≠ front s)
    (he : u ∉ z.support.image (fun t => (front t).core)) :
    ∃ t ∈ z.support.erase s, t.Touches u := by
  have hh : u.head = 1 := by
    have h1 : s.head = 1 := ((Finsupp.mem_supported _ _).mp hz.1 hs).2
    cases meets hu with
    | first => exact (hn rfl).elim
    | second | later => exact h1
  have eq (t : Slat G) (ht : t ∈ z.support) : bd (one t) u = raw (one t) u :=
    ordinary (hd.trans ((Finsupp.mem_supported _ _).mp hz.1 ht).1.ge)
      ((Finsupp.mem_supported _ _).mp hz.1 ht).2 hh
      (fun h => he (Finset.mem_image.mpr ⟨t, ht, h.symm⟩))
  by_contra! h
  have hc : bd z = 0 := hz.2
  rw [expand z, map_sum] at hc
  have hv := DFunLike.congr_fun hc u
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem s hs, map_smul, Finsupp.smul_apply,
    smul_eq_mul, eq s hs, Finsupp.zero_apply] at hv
  · exact mul_ne_zero (Finsupp.mem_support_iff.mp hs) (Finsupp.mem_support_iff.mp hu) hv
  · intro t ht hn'
    have h0 : u ∉ (raw (one t)).support := fun hu' =>
      h t (Finset.mem_erase.mpr ⟨hn', ht⟩) (meets hu')
    rw [map_smul, Finsupp.smul_apply, eq t ht, Finsupp.notMem_support_iff.mp h0, smul_zero]

/-- At most one leading deletion per support term can evade ordinary
face matching. Every other term shares at most two ordinary faces
with the selected tuple. The degree need not be even. -/
theorem lower_bound {z : Chain G} {s : Slat G} (hd : 2 ≤ d) (hz : z ∈ Cycle G d)
    (hs : s ∈ z.support) (hi : d < (entries s).card) : d+2 ≤ 3 * z.support.card := by
  have hl (t : Slat G) (ht : t ∈ z.support) : t.len = d :=
    ((Finsupp.mem_supported _ _).mp hz.1 ht).1
  have h (t : Slat G) (ht : t ∈ z.support.erase s) :
      ∃ E : Finset (Slat G), E.card ≤ 2 ∧ ∀ u, s.Touches u → t.Touches u → u ∈ E := by
    obtain ⟨hne, ht'⟩ := Finset.mem_erase.mp ht
    exact shared ((hl s hs).trans (hl t ht').symm) (Ne.symm hne)
  choose! E hE he using h
  let L := z.support.image (fun t => (front t).core)
  let R := (z.support.erase s).biUnion E
  have hsub : (raw (one s)).support ⊆ insert (front s) (L ∪ R) := by
    intro u hu
    rw [Finset.mem_insert, Finset.mem_union]
    by_cases hn : u = front s
    · exact .inl hn
    by_cases ha : u ∈ L
    · exact .inr (.inl ha)
    obtain ⟨t, ht, hu'⟩ := cover hd hz hs hu hn ha
    exact .inr (.inr (Finset.mem_biUnion.mpr ⟨t, ht, he t ht u (meets hu) hu'⟩))
  have hr : R.card ≤ (z.support.card - 1) * 2 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum hE).trans ?_)
    rw [Finset.sum_const, Finset.card_erase_of_mem hs, smul_eq_mul]
  have hL : L.card ≤ z.support.card := Finset.card_image_le
  have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have he' := Finset.card_union_le L R
  have hn := Finset.card_pos.mpr ⟨s, hs⟩
  have hs' := (raw_distinct s).2 ((hl s hs).trans_lt hi) (by rw [hl s hs]; omega)
  rw [hl s hs] at hs'
  omega

#print axioms shared
#print axioms raw_distinct
#print axioms meets
#print axioms ordinary
#print axioms lower_bound

end SixPoint.FaceCount
