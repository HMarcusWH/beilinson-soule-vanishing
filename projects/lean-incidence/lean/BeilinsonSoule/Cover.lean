module

public import Mathlib.Data.Finset.Card

/-!
Coloring the large faces in the group growth argument.
All sets of vertices are finite, with no global finiteness assumption.
-/

@[expose] public section

namespace BeilinsonSoule.Cover

open Finset Classical

variable {V : Type*} (R : V → V → Prop)

/-- At most n edges, allowing waits. -/
def Reaches : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n+1, x, y => Reaches n x y ∨ ∃ u, Reaches n x u ∧ R u y

private theorem extend {x y : V} {n l : ℕ} (a : n ≤ l) (h : Reaches R n x y) :
    Reaches R l x y := by
  induction a with
  | refl => exact h
  | step _ ih => exact Or.inl ih

open Classical in
noncomputable def fringe (s a : Finset V) :=
  s.filter (fun y => y ∈ a ∨ ∃ x ∈ a, R x y)

noncomputable def ball (s : Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | n+1 => fringe R s (ball s x n)

theorem ball_sub {s : Finset V} {x : V} (hx : x ∈ s) (n : ℕ) :
    ball R s x n ⊆ s := by
  cases n with
  | zero => simpa [ball]
  | succ n => exact filter_subset _ _

private theorem centre {s : Finset V} {x : V} (hx : x ∈ s) (n : ℕ) :
    x ∈ ball R s x n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball, fringe, mem_filter]
    exact ⟨hx, Or.inl ih⟩

private theorem path {s : Finset V} {x y : V} {n : ℕ} (hy : y ∈ ball R s x n) :
    Reaches R n x y := by
  induction n generalizing y with
  | zero => simpa [ball, Reaches, eq_comm] using hy
  | succ n ih =>
    rw [ball, fringe, mem_filter] at hy
    rcases hy.2 with h | ⟨u, hu, r⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨u, ih hu, r⟩

private theorem radius {s : Finset V} {x : V} {L : ℕ} (hx : x ∈ s)
    (small : s.card < 2 ^ L) :
    ∃ r < L, (ball R s x (r+1)).card ≤ 2 * (ball R s x r).card := by
  by_contra no
  have large : ∀ n ≤ L, 2^n ≤ (ball R s x n).card := by
    intro n hn
    induction n with
    | zero => simp [ball]
    | succ n ih =>
      have a : 2 * (ball R s x n).card < (ball R s x (n+1)).card :=
        Nat.lt_of_not_ge (fun e => no ⟨n, hn, e⟩)
      rw [Nat.pow_succ]
      specialize ih (by omega)
      omega
  have h := (large L le_rfl).trans (card_le_card (ball_sub R hx L))
  exact Nat.not_lt_of_le h small

variable (sym : ∀ {x y}, R x y → R y x)

include sym in
private theorem round {L : ℕ} (s : Finset V) (small : s.card < 2^L) :
    ∃ t : Finset V, t ⊆ s ∧ s.card ≤ 2 * t.card ∧
      ∃ c : V → V, (∀ a ∈ t, Reaches R (L-1) (c a) a) ∧
        ∀ a ∈ t, ∀ b ∈ t, R a b → c a = c b := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨x, hx⟩ := ne
      obtain ⟨r, hr, hcard⟩ := radius R hx small
      let A := ball R s x r
      let B := ball R s x (r+1)
      have Bs : B ⊆ s := ball_sub R hx _
      have AB : A ⊆ B := by
        intro a ha
        change a ∈ fringe R s A
        exact mem_filter.mpr ⟨ball_sub R hx r ha, Or.inl ha⟩
      have cut : s \ B ⊂ s := by
        refine ⟨sdiff_subset, fun h => ?_⟩
        exact (mem_sdiff.mp (h hx)).2 (centre R hx _)
      obtain ⟨t, ht, htcard, c, cp, cs⟩ := ih _ cut
        ((card_lt_card cut).trans small)
      have At : Disjoint A t := by
        apply disjoint_left.mpr
        exact fun _ ha h => (mem_sdiff.mp (ht h)).2 (AB ha)
      have sep : ∀ a ∈ A, ∀ b ∈ t, ¬ R a b := by
        intro a ha b hb rel
        obtain ⟨bs, bn⟩ := mem_sdiff.mp (ht hb)
        apply bn
        exact mem_filter.mpr ⟨bs, Or.inr ⟨a, ha, rel⟩⟩
      refine ⟨A ∪ t, union_subset (AB.trans Bs) (ht.trans sdiff_subset), ?_,
        fun a => if a ∈ A then x else c a, ?_, ?_⟩
      · rw [card_union_of_disjoint At]
        have e := card_sdiff_add_card_eq_card Bs
        change B.card ≤ 2 * A.card at hcard
        omega
      · intro a ha
        dsimp only
        by_cases h : a ∈ A
        · rw [ite_eq_left h]
          exact extend R (n := r) (by omega) (path R h)
        · rw [ite_eq_right h]
          exact cp a ((mem_union.mp ha).resolve_left h)
      · intro a ha b hb e
        dsimp only
        rcases mem_union.mp ha with aA | at'
        · rcases mem_union.mp hb with bA | bt
          · rw [ite_eq_left aA, ite_eq_left bA]
          · exact (sep a aA b bt e).elim
        · rcases mem_union.mp hb with bA | bt
          · exact (sep b bA a at' (sym e)).elim
          · rw [ite_eq_right (disjoint_left.mp At · at'), ite_eq_right (disjoint_left.mp At · bt)]
            exact cs a at' b bt e
    · have h : s = ∅ := not_nonempty_iff_eq_empty.mp ne
      subst s
      exact ⟨∅, Subset.rfl, by simp, id, by simp, by simp⟩

include sym in
/-- The selected center controls all vertices connected by edges of one color. -/
theorem coloring {L : ℕ} (s : Finset V) (small : s.card < 2^L) :
    ∃ (f : V → ℕ) (c : V → V),
      (∀ a ∈ s, f a < L ∧ Reaches R (L-1) (c a) a) ∧
        ∀ a ∈ s, ∀ b ∈ s, f a = f b → R a b → c a = c b := by
  classical
  induction L generalizing s with
  | zero =>
    have h : s = ∅ := card_eq_zero.mp (by simpa using small)
    subst s
    exact ⟨fun _ => 0, id, by simp, by simp⟩
  | succ L ih =>
    obtain ⟨t, ht, size, c, cp, cs⟩ := round R sym s small
    have e := card_sdiff_add_card_eq_card ht
    rw [Nat.pow_succ] at small
    obtain ⟨g, d, gp, gs⟩ := ih (s \ t) (by omega)
    refine ⟨fun a => if a ∈ t then L else g a, fun a => if a ∈ t then c a else d a, ?_, ?_⟩
    · intro a ha
      dsimp only
      by_cases h : a ∈ t
      · rw [ite_eq_left h, ite_eq_left h]
        exact ⟨by omega, cp a h⟩
      · rw [ite_eq_right h, ite_eq_right h]
        obtain ⟨p, q⟩ := gp a (mem_sdiff.mpr ⟨ha, h⟩)
        exact ⟨by omega, extend R (by omega) q⟩
    · intro a ha b hb eq adj
      dsimp only at eq ⊢
      by_cases x : a ∈ t <;> by_cases y : b ∈ t
      · rw [ite_eq_left x, ite_eq_left y]
        exact cs a x b y adj
      · rw [ite_eq_left x, ite_eq_right y] at eq
        have := (gp b (mem_sdiff.mpr ⟨hb, y⟩)).1
        omega
      · rw [ite_eq_right x, ite_eq_left y] at eq
        have := (gp a (mem_sdiff.mpr ⟨ha, x⟩)).1
        omega
      · rw [ite_eq_right x, ite_eq_right y] at eq ⊢
        exact gs a (mem_sdiff.mpr ⟨ha, x⟩) b (mem_sdiff.mpr ⟨hb, y⟩) eq adj

end BeilinsonSoule.Cover
