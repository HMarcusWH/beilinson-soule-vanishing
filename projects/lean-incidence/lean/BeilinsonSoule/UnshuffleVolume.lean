module

public import BeilinsonSoule.UnshuffleGram

/-!
The normalized signed shuffle on a Clifford trace. The proof uses
anticommutation below the volume degree and a spanning set above it.
No basis enumeration or choice of a matrix model enters the induction.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Unshuffle

open Finset
variable {α F : Type*} [Field F] {f : List α → F}
    {B : α → α → F} {Z : Finset α} {p : α → α → F} {n : ℕ}

def SwapAt (n : ℕ) (f : List α → F) : Prop :=
  ∀ (u : List α) (a b : α) (v : List α), u.length + v.length + 2 = n →
    f (u ++ a :: b :: v) = -f (u ++ b :: a :: v)

theorem swapAt (g : Gram B f) (small : ∀ w : List α, w.length < n → f w = 0) :
    SwapAt n f := by
  intro u a b v e
  have t := g u a b v
  rw [small (u ++ v) (by simp; omega), mul_zero] at t
  exact eq_neg_of_add_eq_zero_left t

theorem across (h : SwapAt n f) (u v t : List α) (a : α)
    (e : u.length + v.length + t.length + 1 = n) :
    f (u ++ a :: (v ++ t)) = sign F v * f (u ++ v ++ a :: t) := by
  induction v generalizing u with
  | nil => simp
  | cons b v ih =>
    rw [List.cons_append, h u a b _ (by simp at e ⊢; omega), sign_cons]
    have p := ih (u ++ [b]) (by simp at e ⊢; omega)
    simp only [List.append_assoc, List.nil_append, List.cons_append] at p ⊢
    rw [p, neg_mul]

variable (c : Scale F)

theorem lowWalk (h : SwapAt n f) (w u v : List α)
    (e : u.length + v.length + w.length = n) :
    walk c id (fun _ => false) (base f) w u v =
    (2 * c.s)^w.length * f (u ++ v ++ w) := by
  induction w generalizing u v with
  | nil => simp [walk, base]
  | cons a t ih =>
    simp only [List.length_cons] at e
    simp only [walk, act, Bool.false_eq_true, ite_false, id_eq, List.length_cons]
    rw [ih (u ++ [a]) v (by simp; omega), ih u (v ++ [a]) (by simp; omega)]
    have d := across h u v t a (by omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at d ⊢
    rw [d, pow_succ]
    calc
      _ = c.s * (sign F v * sign F v + 1) * (2 * c.s)^t.length *
        f (u ++ (v ++ a :: t)) := by ring
      _ = _ := by rw [sign_mul]; ring

theorem low (h : SwapAt n f) (w : List α) (e : w.length = n) :
    sumOp c f w = (2 * c.s)^w.length * f w := by
  simpa [sumOp, out] using lowWalk c h w [] [] (by simp [e])

theorem scale (q : ℕ) : (2 * c.s)^(2*q) = 2^q := by
  have e : (2 * c.s)^2 = 2 := by
    calc
      _ = 2 * (c.s * c.s + c.s * c.s) := by ring
      _ = _ := by rw [c.double, mul_one]
  rw [pow_mul, e]

theorem span (h : Letters Z p f) (w u : List α) (ne : f (u ++ w) ≠ 0)
    (hu : ∀ a ∈ u, a ∈ Z) :
    ∃ t : List α, t.length = u.length + w.length ∧ (∀ a ∈ t, a ∈ Z) ∧ f t ≠ 0 := by
  induction w generalizing u with
  | nil => exact ⟨u, by simp, hu, by simpa using ne⟩
  | cons a t ih =>
    have e : ∃ i ∈ Z, f (u ++ i :: t) ≠ 0 := by
      by_contra! h0
      apply ne
      rw [h u a t]
      exact sum_eq_zero fun i hi => by rw [h0 i hi, mul_zero]
    obtain ⟨i,hi,fi⟩ := e
    obtain ⟨v,hv,mv,zv⟩ := ih (u ++ [i]) (by simpa using fi) (by
      intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hu b hb
      · exact hi)
    exact ⟨v, by simp at hv ⊢; omega, mv, zv⟩

variable [CharZero F]

theorem unique (h : SwapAt n f) (w u : List α) (e : u.length + w.length = n)
    (ne : f (u ++ w) ≠ 0) : w.Nodup := by
  induction w generalizing u with
  | nil => simp
  | cons a w ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ih (u ++ [a]) (by simp at e ⊢; omega) (by simpa)⟩
    intro m
    obtain ⟨v,t,rfl⟩ := List.append_of_mem m
    simp only [List.length_cons, List.length_append] at e
    have d := h (u ++ v) a a t (by simp; omega)
    have z : (2 : F) * f (u ++ v ++ a :: a :: t) = 0 := by
      rw [two_mul, ← sub_neg_eq_add, ← d, sub_self]
    apply ne
    rw [across h u v (a :: t) a (by simp; omega), (mul_eq_zero.mp z).resolve_left two_ne_zero,
      mul_zero]

theorem high (g : Gram B f) (l : Letters Z p f) (d : ℕ) (size : Z.card ≤ d)
    (small : ∀ t : List α, t.length ≤ d → f t = 0) (w : List α) : f w = 0 := by
  classical
  suffices ∀ n : ℕ, ∀ u : List α, u.length = n → f u = 0 from this w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu
    by_cases h : n ≤ d
    · exact small u (hu.trans_le h)
    have r := swapAt (n := n) g (fun t ht => ih _ ht t rfl)
    by_contra ne
    obtain ⟨v,hv,mv,zv⟩ := span l u [] (by simpa) (by simp)
    simp only [List.length_nil, zero_add, hu] at hv
    have nd := unique r v [] (by simpa) (by simpa)
    have ss : v.toFinset ⊆ Z := fun i hi => mv i (List.mem_toFinset.mp hi)
    have le := card_le_card ss
    rw [List.toFinset_card_of_nodup nd] at le
    omega

/-- B uses the full anticommutator, twice the ordinary inner product. -/
theorem clifford (q : ℕ) (law : Law f) (g : Gram B f) (l : Letters Z p f)
    (size : Z.card ≤ 2*q) (small : ∀ t : List α, t.length < 2*q → f t = 0)
    (w : List α) : sumOp c f w = (2:F)^q * f w := by
  let D := fun t => sumOp c f t - (2:F)^q * f t
  have gd : Gram B D := by
    intro u a b v
    unfold D
    rw [sub_add_sub_comm, gram c law g, ← mul_add, g u a b v]
    ring
  have ld : Letters Z p D := by
    intro u a v
    unfold D
    rw [letters c law l u a v, l u a v, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  apply sub_eq_zero.mp
  apply high gd ld (2*q) size _ w
  intro t h
  have hs : SwapAt t.length f := swapAt g (fun u hu => small u (lt_of_lt_of_le hu h))
  unfold D
  rw [low c hs t rfl]
  rcases h.eq_or_lt with he | ht
  · rw [he, scale, sub_self]
  · rw [small t ht, mul_zero, mul_zero, sub_self]

end BeilinsonSoule.Unshuffle
