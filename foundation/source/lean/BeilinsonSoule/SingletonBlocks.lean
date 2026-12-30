module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import BeilinsonSoule.UnshufflePrism

/-!
The degree bound for each word. Fix the positive sizes of the color blocks.
A term uses a permutation which is increasing within each block. Interchange
two one-letter blocks containing the same output letter. This reverses the
sign and preserves the whole output.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Blocks

open Finset Equiv

variable {m k : ℕ} {α : Type*} [Fintype α] {F : Type*} [Field F] [CharZero F]

open scoped Classical

def Alone (c : Fin m → Fin k) (i : Fin m) : Prop :=
  ∀ j, c j = c i → j = i

def weight (c : Fin m → Fin k) (i : Fin m) : ℕ := by
  classical
  exact if Alone c i then 2 else 1

theorem two (c : Fin m → Fin k) (hit : Function.Surjective c) (a : Fin k) :
    2 ≤ ∑ i ∈ univ.filter (fun i => c i = a), weight c i := by
  classical
  obtain ⟨i, rfl⟩ := hit a
  by_cases h : Alone c i
  · have w : weight c i = 2 := by simp [weight, h]
    rw [← w]
    exact single_le_sum (f := weight c) (fun _ _ => Nat.zero_le _) (by simp)
  · unfold Alone at h
    push Not at h
    obtain ⟨j, hj, ne⟩ := h
    have e : ({i,j} : Finset (Fin m)) ⊆ univ.filter (fun a => c a = c i) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hj]
    have w (x : Fin m) : 1 ≤ weight c x := by unfold weight; split <;> decide
    calc
      2 ≤ ∑ a ∈ ({i,j} : Finset (Fin m)), weight c a := by
        rw [sum_pair ne.symm]
        exact Nat.add_le_add (w i) (w j)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg e (by intros; omega)

theorem count (c : Fin m → Fin k) (hit : Function.Surjective c) :
    2 * k ≤ m + (univ.filter (Alone c)).card := by
  classical
  calc
    2 * k = ∑ _ : Fin k, 2 := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum (s := univ) (fun a _ => two c hit a)
    _ = ∑ i, weight c i := by rw [sum_fiberwise]
    _ = ∑ i : Fin m, (1 + if Alone c i then 1 else 0) := by
      apply sum_congr rfl
      intro x _
      unfold weight
      split <;> rfl
    _ = _ := by simp [sum_add_distrib]

theorem collision (c : Fin m → Fin k) (hit : Function.Surjective c)
    (size : m + Fintype.card α < 2 * k) (y : Fin m → α) :
    ∃ i j, i ≠ j ∧ Alone c i ∧ Alone c j ∧ y i = y j := by
  classical
  let A := univ.filter (Alone c)
  have e : Fintype.card α < A.card := by
    have l := count c hit
    unfold A
    omega
  by_contra! h
  have inj : Set.InjOn y A := by
    intro i hi j hj eq
    by_contra ne
    exact h i j ne (mem_filter.mp hi).2 (mem_filter.mp hj).2 eq
  have le := card_le_univ (A.image y)
  rw [card_image_of_injOn inj] at le
  omega

def Stable (c : Fin m → Fin k) (p : Perm (Fin m)) : Prop :=
  ∀ x y, x < y → c x = c y → p x < p y

theorem swapStable (c : Fin m → Fin k) (p : Perm (Fin m)) (hp : Stable c p)
    (i j : Fin m) (hi : Alone c i) (hj : Alone c j) :
    Stable c (p * swap i j) := by
  intro x y lt eq
  have xi : x ≠ i := by
    rintro rfl
    exact lt.ne (hi y eq.symm).symm
  have xj : x ≠ j := by
    rintro rfl
    exact lt.ne (hj y eq.symm).symm
  have yi : y ≠ i := by
    rintro rfl
    exact lt.ne (hi x eq)
  have yj : y ≠ j := by
    rintro rfl
    exact lt.ne (hj x eq)
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne xi xj,
    swap_apply_of_ne_of_ne yi yj]
  exact hp x y lt eq

def fiber (c : Fin m → Fin k) (x y : Fin m → α) : Finset (Perm (Fin m)) :=
  univ.filter (fun p => Stable c p ∧ x ∘ p = y)

omit [Fintype α] in
theorem swapFiber (c : Fin m → Fin k) (x y : Fin m → α)
    (i j : Fin m) (hi : Alone c i) (hj : Alone c j) (eq : y i = y j)
    (p : Perm (Fin m)) (hp : p ∈ fiber c x y) :
    p * swap i j ∈ fiber c x y := by
  obtain ⟨stable, e⟩ := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem_univ _, swapStable c p stable i j hi hj, ?_⟩
  change (x ∘ p) ∘ (swap i j) = y
  rw [e]
  funext t
  by_cases a : t = i
  · simp [a, eq]
  by_cases b : t = j
  · simp [b, eq]
  exact congrArg y (swap_apply_of_ne_of_ne a b)

def eps (F : Type*) [Field F] (p : Perm (Fin m)) : F := ((Perm.sign p : ℤ) : F)

omit [CharZero F] in
theorem swapped (p : Perm (Fin m)) (i j : Fin m) (ne : i ≠ j) :
    eps F (p * swap i j) = -eps F p := by
  simp [eps, Perm.sign_mul, Perm.sign_swap ne]

theorem cancel (c : Fin m → Fin k) (hit : Function.Surjective c)
    (size : m + Fintype.card α < 2 * k) (x y : Fin m → α) :
    ∑ p ∈ fiber c x y, eps F p = 0 := by
  classical
  obtain ⟨i,j,ne,hi,hj,eq⟩ := collision c hit size y
  have inv (p : Perm (Fin m)) : p * swap i j * swap i j = p := by simp [mul_assoc]
  have e : ∑ p ∈ fiber c x y, eps F p = ∑ p ∈ fiber c x y, -eps F p := by
    apply sum_bij (fun p _ => p * swap i j)
    · exact swapFiber c x y i j hi hj eq
    · exact fun _ _ _ _ h => mul_right_cancel h
    · exact fun p hp => ⟨p * swap i j, swapFiber c x y i j hi hj eq _ hp, inv p⟩
    · intro p _
      rw [swapped _ _ _ ne, neg_neg]
  rw [sum_neg_distrib] at e
  have q : (2 : F) * ∑ p ∈ fiber c x y, eps F p = 0 := by
    rw [two_mul, ← sub_neg_eq_add, ← e, sub_self]
  exact (mul_eq_zero.mp q).resolve_left two_ne_zero

def block (c : Fin m → Fin k) (x : Fin m → α) (f : (Fin m → α) → F) : F :=
  ∑ p ∈ univ.filter (Stable c), eps F p * f (x ∘ p)

theorem bound (c : Fin m → Fin k) (hit : Function.Surjective c)
    (size : m + Fintype.card α < 2 * k) (x : Fin m → α) (f : (Fin m → α) → F) :
    block c x f = 0 := by
  classical
  unfold block
  rw [← sum_fiberwise _ (fun p : Perm (Fin m) => x ∘ p)]
  apply sum_eq_zero
  intro y _
  rw [filter_filter]
  change ∑ p ∈ fiber c x y, eps F p * f (x ∘ p) = 0
  calc
    _ = ∑ p ∈ fiber c x y, eps F p * f y := by
      exact sum_congr rfl fun p hp => congrArg (fun z => eps F p * f z)
        (mem_filter.mp hp).2.2
    _ = 0 := by rw [← sum_mul, cancel c hit size, zero_mul]


/-- Sum over the patterns of nonempty blocks. -/
def coefficient (k : ℕ) (x : Fin m → α) (f : (Fin m → α) → F) : F :=
  ∑ c ∈ univ.filter (fun c : Fin m → Fin k => Monotone c ∧ Function.Surjective c), block c x f

theorem vanishes (size : m + Fintype.card α < 2 * k)
    (x : Fin m → α) (f : (Fin m → α) → F) : coefficient k x f = 0 := by
  apply sum_eq_zero
  exact fun c hc => bound c (mem_filter.mp hc).2.2 size x f

/-- Choose the occupied colors. The positions in each color are in their
original order. This is the numerator before dividing by r^(m/2). -/
def numerator (r : ℕ) (x : Fin m → α) (f : (Fin m → α) → F) : F :=
  ∑ k ∈ range (m+1), (r.choose k : F) * coefficient k x f

theorem truncated (r : ℕ) (x : Fin m → α) (f : (Fin m → α) → F) :
    numerator r x f =
    ∑ k ∈ range (min m ((m + Fintype.card α) / 2) + 1),
      (r.choose k : F) * coefficient k x f := by
  symm
  apply sum_subset (range_mono (by omega))
  intro i hi lo
  rw [mem_range] at hi
  rw [mem_range] at lo
  rw [vanishes (by omega), mul_zero]

end BeilinsonSoule.Blocks
