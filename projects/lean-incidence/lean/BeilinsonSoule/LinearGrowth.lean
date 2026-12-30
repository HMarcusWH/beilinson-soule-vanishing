module

public import BeilinsonSoule.Words

/-!
Repeated optimal unions yield a bound at every radius.
-/

@[expose] public section

namespace BeilinsonSoule.Growth

open Finset Overlap

variable {G : Type*} [Group G] [DecidableEq G]
variable {A B U S : Finset G} {j : ℕ}

theorem extend_plateau (p : 1 ∈ S) (sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (loc : Local S U) (big : words S (j+1) ⊆ U)
    (opt : ∀ W, Local S W → words S j ⊆ W → boundary S U ≤ boundary S W) :
    boundary S (times S U) = boundary S U := by
  have sm : words S j ⊆ U := (words_mono p (Nat.le_succ j)).trans big
  have close : ∀ T ⊆ S, Local S (U ∪ times T U) ∧
      boundary S (U ∪ times T U) = boundary S U := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have e : times ∅ U = ∅ := by ext x; simp [mem_times]
      rw [e, union_empty]
      exact fun _ => ⟨loc, rfl⟩
    | @insert s T _ ih =>
      intro sub
      obtain ⟨hs, ht⟩ := insert_subset_iff.mp sub
      obtain ⟨l, e⟩ := ih ht
      let V := U ∪ times T U
      have c : U ⊆ V := subset_union_left
      have d : words S j ⊆ move s U := by
        intro x hx
        rw [mem_move]
        apply big
        rw [words_left]
        exact mem_times.mpr ⟨s⁻¹, sym _ hs, x, hx, rfl⟩
      have sl := local_move hs loc
      have lu := local_union p l sl
      have li : Local S (V ∩ move s U) := by
        obtain ⟨n, hn⟩ := sl
        exact ⟨n, inter_subset_right.trans hn⟩
      have small := opt _ li (subset_inter (sm.trans c) d)
      have good := opt _ lu ((sm.trans c).trans subset_union_left)
      have ineq := submodular p V (move s U)
      change boundary S V = boundary S U at e
      rw [e, boundary_move] at ineq
      have rewrite : U ∪ times (insert s T) U = V ∪ move s U := by
        rw [← singleton_union, times_union, point_times, union_comm (move s U),
            ← union_assoc]
      rw [rewrite]
      change boundary S U ≤ boundary S (V ∪ move s U) at good
      exact ⟨lu, by omega⟩
  have h := (close S Subset.rfl).2
  rwa [union_eq_right.mpr (times_left p)] at h

theorem plateau_steps (p : 1 ∈ S) (sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (loc : Local S U) (big : words S (j+1) ⊆ U)
    (opt : ∀ W, Local S W → words S j ⊆ W → boundary S U ≤ boundary S W) (h : ℕ) :
    U ⊆ times (words S h) U ∧ boundary S (times (words S h) U) = boundary S U := by
  induction h with
  | zero => rw [words, one_times]; exact ⟨Subset.rfl, rfl⟩
  | succ h ih =>
    rw [words_left, times_assoc]
    have w : Local S (times (words S h) U) := by
      obtain ⟨n, hn⟩ := loc
      exact ⟨h+n, (times_mono Subset.rfl hn).trans (le_of_eq (words_add S h n))⟩
    refine ⟨ih.1.trans (times_left p), (extend_plateau p sym w (big.trans ih.1) ?_).trans ih.2⟩
    intro W l sub
    rw [ih.2]
    exact opt W l sub

/-- Leave A for the first time on one step, then allow up to n further steps. -/
theorem first_exit (p : 1 ∈ S) (A : Finset G) (n : ℕ) :
    times A (words S (n+1)) ⊆ A ∪ times (times A S \ A) (words S n) := by
  induction n with
  | zero =>
    rw [words_one, words, times_one]
    intro x h
    by_cases w : x ∈ A
    · exact mem_union.mpr (Or.inl w)
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨h, w⟩))
  | succ n ih =>
    rw [words_succ S (n+1), ← times_assoc]
    intro x hx
    obtain ⟨y, hy, s, hs, rfl⟩ := mem_times.mp hx
    rcases mem_union.mp (ih hy) with ya | yo
    · by_cases w : y*s ∈ A
      · exact mem_union.mpr (Or.inl w)
      · have d : y*s ∈ times A S \ A :=
          mem_sdiff.mpr ⟨mem_times.mpr ⟨y, ya, s, hs, rfl⟩, w⟩
        have unit : 1 ∈ words S (n+1) := words_mono p (Nat.zero_le _) (mem_singleton_self _)
        exact mem_union.mpr (Or.inr (mem_times.mpr ⟨_, d, 1, unit, mul_one _⟩))
    · rw [words_succ S n, ← times_assoc]
      exact mem_union.mpr (Or.inr (mem_times.mpr ⟨_, yo, s, hs, rfl⟩))

theorem growth_step (p : 1 ∈ S) (u : 1 ∈ U) {d : ℕ} (ud : U ⊆ words S d) (h : ℕ) :
    (times (words S (h+1)) U).card ≤ (times (words S h) U).card +
      boundary S (times (words S h) U) * (words S d).card := by
  let V := times (words S h) U
  have sm : words S h ⊆ V := times_right u
  have sub : times (words S (h+1)) U ⊆ times V (words S (d+1)) := by
    rw [words_succ, times_assoc, words_left]
    exact times_mono sm (times_mono Subset.rfl ud)
  apply le_trans (card_le_card (sub.trans (first_exit p V d)))
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add_left
  rw [boundary, ← card_sdiff_of_subset (times_right p : V ⊆ times V S)]
  exact times_size

/-- At most linear growth in the subgroup, with the original generating set. -/
def LinearGrowth (S : Finset G) :=
  ∃ a b : ℕ, ∀ h : ℕ, (words S h).card ≤ a + h*b

theorem linear_of_plateau (p : 1 ∈ S) (sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (flat : Plateau S) : LinearGrowth S := by
  obtain ⟨j, U, loc, big, opt⟩ := flat
  obtain ⟨d, ud⟩ := loc
  have unit : 1 ∈ U := big (words_mono p (Nat.zero_le _) (mem_singleton_self _))
  let b := boundary S U * (words S d).card
  refine ⟨U.card, b, fun h => ?_⟩
  apply le_trans (card_le_card (times_right unit : words S h ⊆ times (words S h) U))
  induction h with
  | zero => simp [words, one_times]
  | succ h ih =>
    have step := growth_step p unit ud h
    rw [(plateau_steps p sym ⟨d,ud⟩ big opt h).2] at step
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact step.trans (Nat.add_le_add_right ih _)

theorem linear_of_small_ball (p : 1 ∈ S) (sym : ∀ s ∈ S, s⁻¹ ∈ S) {r : ℕ}
    (small : 2*(words S r).card < 2+r*(r+1)) : LinearGrowth S :=
  linear_of_plateau p sym (plateau_of_slow p small)

/-- The quantitative overlap test, with no external growth theorem as a hypothesis. -/
theorem linear_of_overlaps (p : 1 ∈ S) (sym : ∀ s ∈ S, s⁻¹ ∈ S) {D : ℕ}
    (pos : 0 < D) (sizeN : 6*D^2 ≤ A.card)
    (h : ∀ s ∈ S, gap A (move s A) ≤ D) : LinearGrowth S := by
  obtain ⟨_, _, small⟩ := slow A (words S) pos sizeN (word_motion h)
  exact linear_of_small_ball p sym small

end BeilinsonSoule.Growth
