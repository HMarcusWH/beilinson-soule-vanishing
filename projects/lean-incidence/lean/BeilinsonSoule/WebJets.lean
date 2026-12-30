module

public import BeilinsonSoule.AngleCochain

/-!
The moment bound for exterior relations on curves in distinct tangent
directions.  The law on a table asks for the moment equations at a first
nonzero total degree.  All conclusions here use only that condition.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Web

open Finset

variable {F I : Type*} [Field F]

/-- Successive cancellation of one node gives Vandermonde injectivity. -/
theorem moments (s : Finset I) (x : I → F) (hx : Function.Injective x) (c : I → F)
    (h : ∀ j : ℕ, j < s.card → ∑ i ∈ s, c i * x i ^ j = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    have step : ∀ j : ℕ, j < s.card →
        ∑ i ∈ s, (c i * (x i - x a)) * x i ^ j = 0 := by
      intro j hj
      have h₀ := h j (by rw [card_insert_of_notMem ha]; omega)
      have h₁ := h (j+1) (by rw [card_insert_of_notMem ha]; omega)
      rw [sum_insert ha] at h₀ h₁
      calc
        _ = ∑ i ∈ s, (c i * x i ^ (j+1) - x a * (c i * x i ^ j)) := by
          apply sum_congr rfl
          intro i _
          rw [pow_succ]
          ring
        _ = 0 := by
          rw [sum_sub_distrib, ← mul_sum, eq_neg_of_add_eq_zero_right h₁,
            eq_neg_of_add_eq_zero_right h₀, pow_succ]
          ring
    have hz : ∀ i ∈ s, c i = 0 := by
      intro i hi
      have hh := ih _ step i hi
      exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr
        (fun he => ha ((hx he) ▸ hi)))
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · have h₀ := h 0 (by rw [card_insert_of_notMem ha]; omega)
      simp only [pow_zero, mul_one, sum_insert ha, sum_eq_zero hz, add_zero] at h₀
      exact h₀
    exact hz i hi

/-- All moments through a+b are obtained from the two power expansions. -/
theorem mixed (s : Finset I) (x c : I → F) (a b : ℕ)
    (h : ∀ u v : ℕ, u ≤ a → v ≤ b →
        ∑ i ∈ s, c i * x i ^ u * x i ^ v = 0) :
    ∀ j : ℕ, j ≤ a+b → ∑ i ∈ s, c i * x i ^ j = 0 := by
  intro j hj
  have ht := h (min a j) (j-min a j) (by omega) (by omega)
  simpa only [mul_assoc, ← pow_add, show min a j + (j-min a j) = j by omega] using ht

/-- A table consists of one coefficient per direction for each bidegree.
The predicate selects the admissible bidegrees. -/
def Leading (s : Finset I) (x : I → F) (valid : ℕ → ℕ → Prop)
    (A : ℕ → ℕ → I → F) : Prop :=
  ∀ a b, valid a b →
    (∀ p q, valid p q → p+q < a+b → ∀ i ∈ s, A p q i = 0) →
    ∀ j : ℕ, j ≤ a+b → ∑ i ∈ s, A a b i * x i ^ j = 0

/-- At each bidegree it suffices to retain the entries off an arbitrary
set of at most a+b+1 directions. -/
theorem detect (s : Finset I) (x : I → F) (hx : Function.Injective x)
    (valid : ℕ → ℕ → Prop) (A : ℕ → ℕ → I → F) (h : Leading s x valid A)
    (u : ℕ → ℕ → Finset I)
    (hu : ∀ a b, valid a b → u a b ⊆ s ∧ (u a b).card ≤ a+b+1)
    (keep : ∀ a b, valid a b → ∀ i ∈ s, i ∉ u a b → A a b i = 0) :
    ∀ a b, valid a b → ∀ i ∈ s, A a b i = 0 := by
  classical
  suffices hh : ∀ n : ℕ, ∀ a b, valid a b → a+b = n → ∀ i ∈ s, A a b i = 0 from
    fun a b ha => hh _ a b ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab he i hi
    by_cases hm : i ∈ u a b
    · obtain ⟨hs, hc⟩ := hu a b hab
      apply moments (u a b) x hx (A a b) _ i hm
      intro j hj
      have hlead := h a b hab (fun p q hp hlt =>
        ih (p+q) (by omega) p q hp rfl) j (by omega)
      rw [← sum_subset hs (fun l hl hn => by rw [keep a b hab l hl hn, zero_mul])] at hlead
      exact hlead
    exact keep a b hab i hi hm

/-- An exterior relation with both slots of order at least d vanishes
for fewer than 2d+3 directions. -/
theorem threshold (s : Finset I) (x : I → F) (hx : Function.Injective x)
    (d : ℕ) (A : ℕ → ℕ → I → F)
    (h : Leading s x (fun a b => d ≤ a ∧ a < b) A)
    (small : s.card < 2*d+3) :
    ∀ a b, d ≤ a ∧ a < b → ∀ i ∈ s, A a b i = 0 := by
  apply detect s x hx _ A h (fun _ _ => s)
  · intro a b hab
    exact ⟨Subset.rfl, by omega⟩
  · intro a b hab i hi hn
    exact (hn hi).elim

/-- At equality just one scalar at degree (d,d+1) can be free. -/
theorem critical (s : Finset I) (x : I → F) (hx : Function.Injective x)
    (d : ℕ) (A : ℕ → ℕ → I → F)
    (h : Leading s x (fun a b => d ≤ a ∧ a < b) A)
    (small : s.card = 2*d+3) (o : I) (ho : o ∈ s) (first : A d (d+1) o = 0) :
    ∀ a b, d ≤ a ∧ a < b → ∀ i ∈ s, A a b i = 0 := by
  classical
  apply detect s x hx _ A h (fun a b => if a = d ∧ b = d+1 then s.erase o else s)
  · intro a b hab
    split
    · exact ⟨erase_subset .., by rw [card_erase_of_mem ho]; omega⟩
    · exact ⟨Subset.rfl, by omega⟩
  · intro a b hab i hi hn
    split at hn
    · rename_i he
      obtain ⟨rfl,rfl⟩ := he
      have heq : i = o := by
        by_contra ht
        exact hn (mem_erase.mpr ⟨ht,hi⟩)
      simpa only [heq] using first
    exact (hn hi).elim

end BeilinsonSoule.Web
