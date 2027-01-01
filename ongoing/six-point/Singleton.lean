import Retraction
import FaceCount

/-!
# A single exterior simplex

If its second vertex lies outside the allowed subgroups, every normalized
face retaining both initial vertices is forbidden. Only the two leading
deletions can then survive. A surviving tuple with distinct vertices
forces too many internal deletions for these two exceptions to cancel.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.FaceCount
open scoped Classical

namespace WeightProof.Singleton

variable {H : Type} [Group H] {d : ℕ} {b : Chain H}

private theorem normalized (v : Chain H) : N (cone 1 v) = cone 1 v := by
  rw [expand v]
  simp only [map_sum, map_smul, cone_one, N_one, show ∀ a : Slat H, (add 1 a).core =
    add 1 a from fun _ => core_of_head rfl]

private theorem boundary (x : H) (r : Slat H) (h : 0 < r.len) :
    bd (one (add 1 (add x r))) =
      one (add x r).core - (one (add 1 r) - cone 1 (cone x (raw (one r)))) := by
  have step (a : H) (s : Slat H) (hp : 0 < s.len) :
      raw (one (add a s)) = one s - cone a (raw (one s)) := by
    rw [← cone_one, raw_cone, ε_one, aug_eq, ite_eq_right hp.ne', Int.cast_zero, zero_smul, sub_zero]
  rw [bd_eq, step _ _ (by simp [len]), step _ _ h, map_sub, N_one, normalized, map_sub, cone_one]

private theorem other (x : H) (r : Slat H) (h : 0 < r.len)
    (hn : ∀ t ∈ (bd (one (add 1 (add x r)))).support, x ∉ entries t) :
    (bd (one (add 1 (add x r)))).support ⊆ {(add x r).core, add 1 r} ∧
      (raw (one r)).support.card ≤ 2 := by
  have hc : ∀ t ∈ (cone (1:H) (cone x (raw (one r)))).support, x ∈ entries t := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
      (f := add 1) (s := cone x (raw (one r))) ht)
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
      (f := add x) (s := raw (one r)) hu)
    simp [entries]
  constructor
  · intro t ht
    have hh := ht
    rw [boundary _ _ h] at ht
    rcases Finset.mem_union.mp (Finsupp.support_sub ht) with ha | hb
    · exact Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset ha)))
    rcases Finset.mem_union.mp (Finsupp.support_sub hb) with hb | ht'
    · exact Finset.mem_insert_of_mem (Finsupp.support_single_subset hb)
    exact (hn _ hh (hc t ht')).elim
  · let f := fun t => add (1:H) (add x t)
    have hi : Function.Injective f := fun _ _ he => (add.inj (add.inj he).2).2
    refine (Finset.card_le_card_of_injOn (t := {(add x r).core, add 1 r}) f ?_
      hi.injOn).trans Finset.card_le_two
    intro t ht
    by_contra hm
    have ha : f t ≠ (add x r).core := fun he => hm (Finset.mem_insert.mpr (.inl he))
    have hb : f t ≠ add 1 r := fun he => hm (Finset.mem_insert_of_mem
      (Finset.mem_singleton.mpr he))
    have he : bd (one (add 1 (add x r))) (f t) ≠ 0 := by
      have ev (a : H) (c : Chain H) (s : Slat H) : cone a c (add a s) = c s :=
        Finsupp.mapDomain_apply_of_injective (f := add a) (fun _ _ h' => (add.inj h').2) c s
      rw [boundary _ _ h, Finsupp.sub_apply, Finsupp.sub_apply, one, one,
        Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hb, zero_sub, zero_sub, neg_neg]
      unfold f
      rw [ev, ev]
      exact Finsupp.mem_support_iff.mp ht
    exact hn _ (Finsupp.mem_support_iff.mpr he) (by simp [f, entries])

private theorem visible (hd : 3 ≤ d) {x : H} {r : Slat H} (hl : r.len + 1 = d)
    (ht : ∃ t ∈ (bd (one (add 1 (add x r)))).support, d < (entries t).card) :
    ∃ t ∈ (bd (one (add 1 (add x r)))).support, x ∈ entries t := by
  by_contra! h
  obtain ⟨hs, hc⟩ := other x r (by omega) h
  obtain ⟨t, hmem, hcard⟩ := ht
  have he : d < (entries r).card + 1 := by
    rcases Finset.mem_insert.mp (hs hmem) with rfl | he
    · rw [core, tag, entries_map] at hcard
      exact hcard.trans_le (Finset.card_image_le.trans (Finset.card_insert_le _ _))
    rw [Finset.mem_singleton.mp he, entries] at hcard
    exact hcard.trans_le (Finset.card_insert_le _ _)
  have := (raw_distinct r).2 (by omega) (by omega)
  omega

private theorem from_second {x : H} {r : Slat H} (U : Subgroup H)
    (hx : x ∈ U) (hb : b.support = {add 1 (add x r)}) : Retraction.Heads U b := by
  intro t ht
  rw [expand b, hb, Finset.sum_singleton, map_smul] at ht
  have he := Finsupp.mem_support_iff.mp (Finsupp.support_smul ht)
  rw [raw_one, ofIntegral_apply, Int.cast_ne_zero] at he
  cases touches_bord he with
  | first => exact hx
  | later => exact U.one_mem

/-- It suffices that each vertex of each boundary term belong to the
union. The choice of subgroup can vary even within one tuple. -/
theorem heads_union (U V : Subgroup H) (hd : 3 ≤ d) (hb : b ∈ Graded H (d+1))
    (hs : b.support.card ≤ 1)
    (he : ∀ s ∈ (bd b).support, ∀ x ∈ entries s, x ∈ U ∨ x ∈ V)
    (ht : ∃ t ∈ (bd b).support, d < (entries t).card) :
    Retraction.Heads U b ∨ Retraction.Heads V b := by
  have hn : b ≠ 0 := by
    intro h
    simp [h] at ht
  have hp := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hn)
  obtain ⟨s, hh⟩ := Finset.card_eq_one.mp (show b.support.card = 1 by omega)
  have hm : s ∈ b.support := hh.symm ▸ Finset.mem_singleton_self s
  have hg : s.len = d+1 ∧ s.head = 1 := (Finsupp.mem_supported _ _).mp hb hm
  have eq : (bd b).support = (bd (one s)).support := by
    have e : b = b s • one s := by
      conv_lhs => rw [expand b, hh, Finset.sum_singleton]
    conv_lhs => rw [e, map_smul]
    ext t
    rw [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul, Finsupp.mem_support_iff,
      mul_ne_zero_iff, and_iff_right (Finsupp.mem_support_iff.mp hm)]
  rw [eq] at ht he
  cases s with
  | tip => simp [len] at hg
  | add y s =>
    have hy : y = 1 := hg.2
    subst y
    cases s with
    | tip => simp [len] at hg; omega
    | add x r =>
      obtain ⟨t, hmem, hx⟩ := visible hd (Nat.succ.inj hg.1) ht
      exact (he _ hmem _ hx).imp (fun hu => from_second _ hu hh)
        (fun hv => from_second _ hv hh)

/-- A single witness with one boundary tuple of distinct vertices has
all surviving raw face heads in one of the two allowed subgroups. -/
theorem heads (U V : Subgroup H) (hd : 4 ≤ d) (hb : b ∈ Graded H (d+1))
    (hs : b.support.card ≤ 1)
    (he : ∀ s ∈ (bd b).support, (∀ x ∈ entries s, x ∈ U) ∨ (∀ x ∈ entries s, x ∈ V))
    (ht : ∃ t ∈ (bd b).support, d < (entries t).card) :
    Retraction.Heads U b ∨ Retraction.Heads V b :=
  heads_union U V (by omega) hb hs
    (fun s h x hx => (he s h).imp (fun hu => hu x hx) (fun hv => hv x hx)) ht

#print axioms heads_union
#print axioms heads

end WeightProof.Singleton
