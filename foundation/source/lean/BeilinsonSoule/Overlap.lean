module

public import BeilinsonSoule.Cover
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod

/-!
Large intersections in a group, with no restriction on the orders of its elements.
The transports are chosen once per index. The resulting bound holds for every
label realizing an overlap, including every label on a loop.
-/

@[expose] public section

namespace BeilinsonSoule.Overlap

open Finset Cover

variable {G : Type*} [Group G] [DecidableEq G]

def move (g : G) (A : Finset G) := A.image (g * ·)

theorem mem_move {g x : G} {A : Finset G} : x ∈ move g A ↔ g⁻¹ * x ∈ A := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    simpa
  · intro h
    exact mem_image.mpr ⟨_, h, mul_inv_cancel_left g x⟩

theorem size (g : G) (A : Finset G) : (move g A).card = A.card :=
  card_image_of_injective _ (fun _ _ h => mul_left_cancel h)

theorem mul_move (g h : G) (A : Finset G) : move (g*h) A = move g (move h A) := by
  ext
  simp only [mem_move, mul_inv_rev, mul_assoc]

theorem one_move (A : Finset G) : move 1 A = A := by
  ext
  simp [mem_move]

def gap (A B : Finset G) := (A \ B).card

omit [Group G] in
theorem gap_self (A : Finset G) : gap A A = 0 := by simp [gap]

omit [Group G] in
theorem gap_triangle (A B C : Finset G) : gap A C ≤ gap A B + gap B C := by
  apply le_trans _ (card_union_le (A \ B) (B \ C))
  apply card_le_card
  intro x hx
  obtain ⟨h, q⟩ := mem_sdiff.mp hx
  by_cases e : x ∈ B
  · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨e, q⟩))
  · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h, e⟩))

theorem gap_move (g : G) (A B : Finset G) : gap (move g A) (move g B) = gap A B := by
  have e : move g A \ move g B = move g (A \ B) := by
    ext
    simp only [mem_sdiff, mem_move]
  rw [gap, e, size, gap]

omit [Group G] in
theorem gap_symm {A B : Finset G} (h : A.card = B.card) : gap A B = gap B A := by
  rw [gap, gap, card_sdiff, card_sdiff, inter_comm, h]

theorem gap_flip {A B : Finset G} (g : G) (h : A.card = B.card) :
    gap A (move g B) = gap B (move g⁻¹ A) := by
  rw [gap_symm (h.trans (size g B).symm), ← gap_move g⁻¹, ← mul_move,
    inv_mul_cancel, one_move]

theorem gap_mul (A B C : Finset G) (g h : G) :
    gap A (move (g*h) C) ≤ gap A (move g B) + gap B (move h C) := by
  rw [mul_move]
  apply le_trans (gap_triangle _ (move g B) _)
  rw [gap_move]

variable {V : Type*} (T : V → Finset G) (k : ℕ)

def Related (i j : V) := ∃ g, gap (T i) (move g (T j)) ≤ k

theorem transport {i j : V} {r : ℕ} (h : Reaches (Related T k) r i j) :
    ∃ g, gap (T i) (move g (T j)) ≤ r*k := by
  induction r generalizing j with
  | zero =>
    change i = j at h
    subst j
    exact ⟨1, by rw [one_move, gap_self, Nat.zero_mul]⟩
  | succ r ih =>
    rcases h with p | ⟨u, p, a, ha⟩
    · obtain ⟨g, hg⟩ := ih p
      exact ⟨g, hg.trans (Nat.mul_le_mul_right k (Nat.le_succ r))⟩
    · obtain ⟨g, hg⟩ := ih p
      refine ⟨g*a, (gap_mul _ (T u) _ _ _).trans ?_⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add hg ha

/-- Uniform local displacement after a single change of frames per index. -/
theorem frames {N L : ℕ} (hc : ∀ i, (T i).card = N) (s : Finset V)
    (small : s.card < 2 ^ L) :
    ∃ (f : V → ℕ) (c : V → V) (u : V → G),
      (∀ i ∈ s, f i < L ∧ gap (T (c i)) (move (u i) (T i)) ≤ (L-1)*k) ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = f j → ∀ g, gap (T i) (move g (T j)) ≤ k →
        c i = c j ∧ gap (T (c i)) (move (u i * g * (u j)⁻¹) (T (c i))) ≤ (2*L-1)*k := by
  classical
  have sym : ∀ {i j}, Related T k i j → Related T k j i := by
    rintro i j ⟨g, h⟩
    rw [gap_flip g ((hc i).trans (hc j).symm)] at h
    exact ⟨g⁻¹, h⟩
  obtain ⟨f, c, cp, cs⟩ := coloring _ sym s small
  have eu : ∀ i, ∃ g, i ∈ s → gap (T (c i)) (move g (T i)) ≤ (L-1)*k := by
    intro i
    by_cases h : i ∈ s
    · obtain ⟨g, hg⟩ := transport _ _ (cp i h).2
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun p => (h p).elim⟩
  let u := fun i => (eu i).choose
  have hu : ∀ i ∈ s, gap (T (c i)) (move (u i) (T i)) ≤ (L-1)*k :=
    fun i => (eu i).choose_spec
  refine ⟨f, c, u, fun i h => ⟨(cp i h).1, hu i h⟩, ?_⟩
  intro i hi j hj eq g hg
  have centre := cs i hi j hj eq ⟨g, hg⟩
  have h := hu j hj
  rw [gap_flip _ ((hc _).trans (hc j).symm), ← centre] at h
  have l := (cp i hi).1
  refine ⟨centre, (gap_mul _ (T j) _ _ _).trans ?_⟩
  have e : 2*L-1 = (L-1+1)+(L-1) := by omega
  rw [e, Nat.add_mul, Nat.succ_mul]
  exact Nat.add_le_add ((gap_mul _ (T i) _ _ _).trans (Nat.add_le_add (hu i hi) hg)) h

/-- No double counting even when the translates have stabilizers. -/
theorem mass (A B : Finset G) :
    ∑ g ∈ B, (A ∩ move g A).card ≤ A.card * A.card := by
  let t : G → Finset G := fun g => A ∩ move g A
  change ∑ g ∈ B, (t g).card ≤ _
  rw [← card_sigma, ← card_product]
  apply card_le_card_of_injOn (fun p : Σ _ : G, G => (p.2, p.1⁻¹ * p.2))
  · intro p hp
    obtain ⟨a, b⟩ := mem_inter.mp (mem_sigma.mp hp).2
    exact mem_product.mpr ⟨a, mem_move.mp b⟩
  · rintro ⟨g, x⟩ _ ⟨h, y⟩ _ eq
    change (x, g⁻¹*x) = (y, h⁻¹*y) at eq
    obtain ⟨rfl, e⟩ := Prod.mk.inj eq
    have gh : g = h := inv_injective (mul_right_cancel e)
    rw [gh]

/-- At most twice as many such motions as vertices of the set. -/
theorem few (A B : Finset G) (pos : 0 < A.card)
    (half : ∀ g ∈ B, 2 * gap A (move g A) ≤ A.card) :
    B.card ≤ 2*A.card := by
  have large : ∀ g ∈ B, A.card ≤ 2 * (A ∩ move g A).card := by
    intro g hg
    have h := half g hg
    rw [gap, card_sdiff, inter_comm] at h
    omega
  have bound : B.card * A.card ≤ (2*A.card) * A.card := by
    calc
      _ = ∑ _g ∈ B, A.card := by simp
      _ ≤ ∑ g ∈ B, 2 * (A ∩ move g A).card := sum_le_sum large
      _ = 2 * ∑ g ∈ B, (A ∩ move g A).card := by simp only [Nat.two_mul, sum_add_distrib]
      _ ≤ 2 * (A.card * A.card) := Nat.mul_le_mul_left _ (mass _ _)
      _ = _ := (Nat.mul_assoc _ _ _).symm
  exact Nat.le_of_mul_le_mul_right bound pos

end BeilinsonSoule.Overlap
