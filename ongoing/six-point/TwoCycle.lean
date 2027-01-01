import Degenerate
import Progression
import Mathlib.Algebra.Order.Field.Rat

/-!
Two-term cycles in even degrees at least four. A test depending on the
first four vertices separates the boundaries of tuples with different
second vertices as soon as one of the tuples has distinct entries.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace SixPoint.TwoCycle

variable {G : Type} {d : ℕ}

def test (f : Slat G → ℚ) : Chain G →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ f

private theorem test_one (f : Slat G → ℚ) (s : Slat G) : test f (one s) = f s := by
  rw [test, one, Finsupp.linearCombination_single, one_smul]

private theorem test_cone (f : Slat G → ℚ) (a : G) (x : Chain G) :
    test f (cone a x) = test (fun t => f (add a t)) x := by
  rw [expand x]
  simp only [map_sum, map_smul, cone_one, test_one]

/-- Include the empty face with value e, so the recurrence also handles
the last deletion of an edge. -/
def faces (f : Slat G → ℚ) (e : ℚ) (s : Slat G) : ℚ :=
  test f (raw (one s)) + ε (one s) * e

theorem faces_add (f : Slat G → ℚ) (e : ℚ) (a : G) (s : Slat G) :
    faces f e (add a s) = f s - faces (fun t => f (add a t)) (f (tip a)) s := by
  rw [faces, ← cone_one, raw_cone, ε_cone, zero_mul, add_zero, map_sub, map_sub, test_cone,
    map_smul, test_one, test_one, smul_eq_mul, faces, sub_add_eq_sub_sub]

theorem faces_const (q : ℚ) (s : Slat G) :
    faces (fun _ => q) q s = if s.len % 2 = 0 then q else 0 := by
  induction s with
  | tip a => simp [faces, raw_one, bord, ε_one, aug, len]
  | add v s ih =>
    rw [faces_add, ih, len]
    split_ifs <;> first | omega | exact sub_self _ | exact sub_zero _

variable [Group G]

theorem test_bd (f : Slat G → ℚ) (s : Slat G) :
    test f (bd (one s)) = faces (fun t => f t.core) 0 s := by
  rw [bd_eq, faces, mul_zero, add_zero, expand (raw (one s))]
  simp only [map_sum, map_smul, N_one, test_one]

theorem test_const (s : Slat G) (hp : 0 < s.len) (he : Even s.len) :
    test (fun _ => 1) (bd (one s)) = 1 := by
  rw [test_bd, show faces (fun _ : Slat G => 1) 0 s = faces (fun _ => 1) 1 s from by
    simp only [faces, ε_one, aug_eq, ite_eq_right hp.ne', Int.cast_zero, zero_mul],
    faces_const, ite_eq_left (Nat.even_iff.mp he)]

private def mark (a b c : G) : Slat G → ℚ
  | add _ (add u (add v r)) => if u = a ∧ (v ≠ b ∨ r.head = c) then 1 else 0
  | _ => 0

omit [Group G] in
private theorem mark_bounds (a b c : G) (s : Slat G) :
    0 ≤ mark a b c s ∧ mark a b c s ≤ 1 := by
  unfold mark
  split
  · split <;> simp
  · simp

private theorem mark_formula (a b c u v w : G) (s : Slat G) (he : Even s.len) :
    test (mark a b c) (bd (one (add 1 (add u (add v (add w s)))))) =
      mark a b c (add u (add v (add w s))).core -
      (mark a b c (add 1 (add v (add w s))) -
      (mark a b c (add 1 (add u (add w s))) -
      (mark a b c (add 1 (add u (add v s))) -
       mark a b c (add 1 (add u (add v (tip w))))))) := by
  have hc (t : Slat G) : (add 1 t).core = add 1 t := core_of_head rfl
  have hm (r : Slat G) : mark a b c (add 1 (add u (add v (add w r)))) =
      mark a b c (add 1 (add u (add v (tip w)))) := by
    simp [mark, head]
    split_ifs <;> rfl
  simp only [test_bd, faces_add, hc, hm, faces_const, Nat.even_iff.mp he, ite_true]

omit [Group G] in
theorem entries_le (s : Slat G) : (entries s).card ≤ s.len + 1 := by
  induction s with
  | tip => simp [entries, len]
  | add v s ih => exact (Finset.card_insert_le v (entries s)).trans (Nat.succ_le_succ ih)

omit [Group G] in
private theorem separate {a : G} {s : Slat G} (h : (add a s).len < (entries (add a s)).card) :
    s.head ≠ a ∧ s.len < (entries s).card := by
  rw [entries, len] at h
  have he := entries_le s
  constructor
  · intro hn
    have hm : a ∈ entries s := by
      rw [← hn]
      cases s <;> simp [head, entries]
    rw [Finset.card_insert_of_mem hm] at h
    omega
  · have := Finset.card_insert_le a (entries s)
    omega

private def second (s : Slat G) : G :=
  match s with
  | tip a => a
  | add _ t => t.head

theorem prefix_four {s : Slat G} (hs : 4 ≤ s.len) (h1 : s.head = 1)
    (he : Even s.len) :
    ∃ a b c r, s = add 1 (add a (add b (add c r))) ∧ Even r.len := by
  cases s with
  | tip => simp [len] at hs
  | add x s =>
    change x = 1 at h1
    subst x
    cases s with
    | tip => simp [len] at hs
    | add a t =>
      cases t with
      | tip => simp [len] at hs
      | add b u =>
        cases u with
        | tip => simp [len] at hs
        | add c r =>
          refine ⟨a, b, c, r, rfl, ?_⟩
          simp only [Nat.even_iff, len] at he ⊢
          omega

private theorem same_second {s t : Slat G} (hd : 4 ≤ d) (he : Even d)
    (hs : s.len = d ∧ s.head = 1) (ht : t.len = d ∧ t.head = 1)
    (hinj : d < (entries s).card) (hb : bd (one s) = bd (one t)) :
    second s = second t := by
  obtain ⟨a, b, c, r, rfl, hr⟩ := prefix_four (hd.trans hs.1.ge) hs.2 (hs.1.symm ▸ he)
  obtain ⟨u, v, w, p, rfl, hp⟩ := prefix_four (hd.trans ht.1.ge) ht.2 (ht.1.symm ▸ he)
  by_contra hn
  change a ≠ u at hn
  have h := (separate (hs.1.trans_lt hinj)).2
  obtain ⟨hb', h⟩ := separate h
  obtain ⟨hc', h⟩ := separate h
  have hr' := (separate h).1
  change b ≠ a at hb'
  change c ≠ b at hc'
  have e := congrArg (test (mark a b c)) hb
  rw [mark_formula _ _ _ _ _ _ _ hr, mark_formula _ _ _ _ _ _ _ hp] at e
  have hl := (mark_bounds a b c (add a (add b (add c r))).core).1
  have hu := (mark_bounds a b c (add u (add v (add w p))).core).2
  have hm := (mark_bounds a b c (add 1 (add v (add w p)))).1
  simp only [mark, hb', hc', hr', Ne.symm hn, show (tip c).head = c from rfl, false_and,
    true_and, true_or, ne_eq, not_true_eq_false, false_or, not_false_eq_true,
    ite_true, ite_false] at e hl hu hm
  grind

private theorem same_boundary {z : Chain G} {s t : Slat G} (hd : 0 < d) (he : Even d)
    (hz : z ∈ Cycle G d) (hm : z.support.card ≤ 2)
    (hs : s ∈ z.support) (ht : t ∈ z.support) : bd (one s) = bd (one t) := by
  by_cases hn : s = t
  · rw [hn]
  have h : {s, t} = z.support := Finset.eq_of_subset_of_card_le (Finset.insert_subset hs (Finset.singleton_subset_iff.mpr ht))
    (by rw [Finset.card_pair hn]; exact hm)
  have hc : bd z = 0 := hz.2
  rw [expand z, ← h, Finset.sum_pair hn, map_add, map_smul, map_smul] at hc
  have e := congrArg (test (fun _ => 1)) hc
  have hl : s.len = d := ((Finsupp.mem_supported _ _).mp hz.1 hs).1
  have hl' : t.len = d := ((Finsupp.mem_supported _ _).mp hz.1 ht).1
  rw [map_add, map_smul, map_smul, test_const s (hl.symm ▸ hd) (hl.symm ▸ he),
    test_const t (hl'.symm ▸ hd) (hl'.symm ▸ he), smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    map_zero] at e
  rw [eq_neg_of_add_eq_zero_right e, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hc
  exact sub_eq_zero.mp ((smul_eq_zero.mp hc).resolve_left (Finsupp.mem_support_iff.mp hs))

/-- The two costs come from repeated vertices and two face heads. -/
def bound (d : ℕ) : ℕ := max (2 * Degenerate.price d) (Progression.bound d 2 1)

/-- In every group, an even-dimensional cycle of support at most two
fills uniformly starting in degree four. -/
theorem fill {z : Chain G} (hd : 4 ≤ d) (he : Even d)
    (hz : z ∈ Cycle G d) (hm : z.support.card ≤ 2) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧ v.support.card ≤ bound d := by
  by_cases h : ∀ s ∈ z.support, (entries s).card ≤ d
  · obtain ⟨v, hv, hb, hc⟩ := Degenerate.fill hz h
    exact ⟨v, hv, hb, hc.trans (le_max_of_le_left (Nat.mul_le_mul_right _ hm))⟩
  push Not at h
  obtain ⟨s, hs, hi⟩ := h
  have ht (t : Slat G) (ht : t ∈ z.support) : second s = second t :=
    same_second hd he ((Finsupp.mem_supported _ _).mp hz.1 hs)
      ((Finsupp.mem_supported _ _).mp hz.1 ht) hi (same_boundary (by omega) he hz hm hs ht)
  have heads : ∀ t ∈ (raw z).support, t.head = 1 ∨ t.head = second s := by
    intro t ht'
    rw [expand z, map_sum] at ht'
    obtain ⟨u, hu, he⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht')
    rw [map_smul, raw_one] at he
    have hb := Finsupp.mem_support_iff.mp (Finsupp.support_smul he)
    rw [ofIntegral_apply, Int.cast_ne_zero] at hb
    have h1 : u.head = 1 := ((Finsupp.mem_supported _ _).mp hz.1 hu).2
    have h2 := ht u hu
    cases touches_bord hb with
    | first => exact .inr h2.symm
    | second => exact .inl h1
    | later => exact .inl h1
  obtain ⟨v, hv, hb, hc⟩ := Progression.two_heads (by omega) hz hm 1 (second s) heads
  exact ⟨v, hv, hb, le_max_of_le_right hc⟩

#print axioms faces_add
#print axioms faces_const
#print axioms test_bd
#print axioms test_const
#print axioms entries_le
#print axioms prefix_four
#print axioms fill

end SixPoint.TwoCycle
