import Diagonal
import Mathlib.Algebra.Order.Field.Rat

/-!
# Odd-dimensional boundary coefficients

Consecutive deletions in a run of equal vertices cancel in pairs. A
negative ordinary coefficient in even dimension cannot delete either
the first or the last vertex. Thus it cannot collide after translation
with the first deletion of an odd-dimensional simplex.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open scoped Classical

namespace WeightProof.OddFace

variable {G : Type}

private def last : Slat G → G
  | tip a => a
  | add _ s => last s

private theorem estimates (s t : Slat G) :
    -1 ≤ s.bord t ∧ s.bord t ≤ 1 ∧ (s.bord t < 0 → ∀ a, s ≠ add a t) ∧
    (last s ≠ last t → (s.len % 2 = 0 → 0 ≤ s.bord t) ∧
      (s.len % 2 = 1 → s.bord t ≤ 0)) := by
  induction s generalizing t with
  | tip => simp [bord]
  | add a s ih =>
    cases s with
    | tip b =>
      simp only [bord, aug, Finsupp.mapDomain_zero, sub_zero, Finsupp.sub_apply,
        Finsupp.single_apply, last, len]
      split_ifs <;> grind [last]
    | add b u =>
      rw [bord, aug, Finsupp.single_zero, sub_zero, Finsupp.sub_apply]
      by_cases h : t ∈ Set.range (add a)
      · obtain ⟨v, rfl⟩ := h
        rw [Finsupp.mapDomain_apply_of_injective (f := add a)
          (fun _ _ h' => (add.inj h').2)]
        have hi := ih v
        simp only [last, len] at hi ⊢
        by_cases he : add a v = add b u
        · rw [Finsupp.single_apply, ite_eq_left he.symm]
          have := hi.2.2.1
          grind
        rw [Finsupp.single_eq_of_ne he]
        grind
      rw [Finsupp.mapDomain_of_notMem_range _ _ h, sub_zero, Finsupp.single_apply]
      simp only [last, len]
      split <;> grind [last]


theorem raw_bound (s t : Slat G) : -1 ≤ s.bord t ∧ s.bord t ≤ 1 :=
  ⟨(estimates s t).1, (estimates s t).2.1⟩

variable [Group G]

private theorem last_tag (s : Slat G) (a : G) : last (s.tag a) = last s * a := by
  induction s with
  | tip => rfl
  | add _ _ ih => exact ih

private theorem fixed {s t : Slat G} (hc : s.core = t.core) (hl : last s = last t) :
    s = t := by
  have he := congrArg last hc
  rw [core, core, last_tag, last_tag, hl] at he
  have hh : s.head = t.head := inv_injective (mul_left_cancel he)
  calc
    _ = s.core.tag s.head := (tag_core s).symm
    _ = t := by rw [hh, hc, tag_core]

private theorem entry (x : G) (s t : Slat G) (he : Even s.len) :
    -1 ≤ (add x s).delta t ∧ (add x s).delta t ≤ 1 := by
  cases s with
  | tip y =>
    have h (a : G) : (tip a).core = tip 1 := by simp [core, tag, Slat.map, head]
    simp [delta, bord, Finsupp.mapDomain_sub, h, aug]
  | add y r =>
    let s := add y r
    let f := core ∘ add x
    have hi : Function.Injective f := by
      intro u v e
      have hh := congrArg (Slat.tag x) e
      change (add x u).core.tag (add x u).head = (add x v).core.tag (add x v).head at hh
      rw [tag_core, tag_core] at hh
      exact (add.inj hh).2
    rw [delta, bord, aug, Finsupp.single_zero, sub_zero, Finsupp.mapDomain_sub,
      Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp, Finsupp.sub_apply]
    change -1 ≤ Finsupp.single s.core (1 : ℤ) t - s.bord.mapDomain f t ∧
      Finsupp.single s.core (1 : ℤ) t - s.bord.mapDomain f t ≤ 1
    by_cases h : t ∈ Set.range f
    · obtain ⟨v, rfl⟩ := h
      rw [Finsupp.mapDomain_apply_of_injective hi, Finsupp.single_apply]
      obtain ⟨hl, hu, neg, sign⟩ := estimates s v
      split
      · rename_i e
        have hn : 0 ≤ s.bord v := by
          by_contra! h'
          have hlast : last s = last v := by
            by_contra hh
            exact h'.not_ge ((sign hh).1 (Nat.even_iff.mp he))
          exact neg h' x (fixed (t := add x v) e hlast)
        omega
      omega
    rw [Finsupp.mapDomain_of_notMem_range _ _ h, sub_zero, Finsupp.single_apply]
    split <;> omega

/-- Each normalized face of an odd-dimensional simplex has coefficient
zero, one, or minus one, including when vertices repeat. -/
theorem bound {d : ℕ} (hd : Even d) (s : Slat G) (hs : s.len = d+1) (t : Slat G) :
    |bd (one s) t| ≤ (1 : ℚ) := by
  cases s with
  | tip => simp [len] at hs
  | add x s =>
    have he : Even s.len := (Nat.succ.inj hs).symm ▸ hd
    rw [bd_one, ofIntegral_apply, abs_le]
    exact_mod_cast entry x s t he

/-- In even dimensions a surviving ordinary face with head one cannot
cancel under normalization when the simplex has distinct vertices. -/
theorem even {d : ℕ} (he : Even d) (s : Slat G) (hs : s.len = d) (hh : s.head = 1)
    (hi : d < (entries s).card) (t : Slat G) (ht : t.head = 1)
    (hn : raw (one s) t ≠ 0) : bd (one s) t ≠ 0 := by
  rw [raw_one, ofIntegral_apply, Int.cast_ne_zero] at hn
  rw [bd_one, ofIntegral_apply, Int.cast_ne_zero]
  cases s with
  | tip => simp [bord] at hn
  | add x r =>
    change x = 1 at hh
    subst x
    have hr : r.head ≠ 1 := by
      intro h
      have hm : 1 ∈ entries r := by rw [← h]; cases r <;> simp [head, entries]
      rw [entries, Finset.card_insert_of_mem hm] at hi
      exact hi.not_ge ((SixPoint.Diagonal.entries_le r).trans hs.le)
    have hne : t ≠ r := fun e => hr (e ▸ ht)
    have ho : r.len % 2 = 1 := by
      rw [Nat.even_iff] at he
      rw [len] at hs
      omega
    have ha : r.aug = 0 := by rw [aug_eq, ite_eq_right (by omega : r.len ≠ 0)]
    rw [bord, ha, Finsupp.single_zero, sub_zero, Finsupp.sub_apply,
      Finsupp.single_eq_of_ne hne, zero_sub, neg_ne_zero] at hn
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
      (Finsupp.mem_support_iff.mpr hn))
    have hj : Function.Injective (core ∘ add (1 : G)) := by
      intro u v h
      simp only [Function.comp_apply, core_of_head (t := add 1 _) rfl] at h
      exact (add.inj h).2
    rw [Finsupp.mapDomain_apply_of_injective (f := add 1)
      (fun _ _ h' => (add.inj h').2)] at hn
    rw [delta, bord, ha, Finsupp.single_zero, sub_zero, Finsupp.mapDomain_sub,
      Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp, Finsupp.sub_apply]
    have e : (core ∘ add (1 : G)) v = add 1 v := core_of_head rfl
    rw [show (r.bord.mapDomain (core ∘ add 1)) (add 1 v) = r.bord v from
      e ▸ Finsupp.mapDomain_apply_of_injective hj r.bord v, Finsupp.single_apply]
    split
    · rename_i h
      have hl : last r ≠ last v := fun h' => hne
        (fixed (s := r) (t := add 1 v) (h.trans e.symm) h').symm
      have := ((estimates r v).2.2.2 hl).2 ho
      omega
    rwa [zero_sub, neg_ne_zero]

#print axioms raw_bound
#print axioms bound
#print axioms even

end WeightProof.OddFace
