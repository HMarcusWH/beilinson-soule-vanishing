module

public import BeilinsonSoule.PlaneProjection

/-!
Numerical descent on a common resolution. The intersection form,
presence of the centres and interpretation of the classes are external.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Plane

open Finset

variable {I : Type*}

theorem one_ruling (s : Finset I) (b : I → ℤ) (a x : ℤ)
    (h : a - x = 1) (pos : ∀ i ∈ s, 0 ≤ b i)
    (lin : x + ∑ i ∈ s, b i = 3 * (a - 1))
    (sq : x^2 + ∑ i ∈ s, (b i)^2 = a^2 - 1) :
    (∑ i ∈ s, b i = 2 * (a-1)) ∧ (∀ i ∈ s, b i = 0 ∨ b i = 1) := by
  have counts : ∑ i ∈ s, b i = 2 * (a-1) := by omega
  have sames : ∑ i ∈ s, (b i)^2 - ∑ i ∈ s, b i = 0 := by
    rw [counts]
    rw [show x = a-1 by omega] at sq
    rw [show a^2-1 = (a-1)^2 + 2*(a-1) by ring] at sq
    omega
  rw [← sum_sub_distrib] at sames
  have low : ∀ i ∈ s, 0 ≤ (b i)^2 - b i := by
    intro i hi
    have p := pos i hi
    by_cases hz : b i = 0
    · simp [hz]
    rw [show (b i)^2 - b i = b i * (b i - 1) by ring]
    exact mul_nonneg p (by omega)
  refine ⟨counts,?_⟩
  intro i hi
  have m := (sum_eq_zero_iff_of_nonneg low).mp sames i hi
  have f : b i * (b i - 1) = 0 := by rw [show b i * (b i - 1) = (b i)^2 - b i by ring,m]
  rcases mul_eq_zero.mp f with d|d
  · exact Or.inl d
  · omega

theorem two_rulings [DecidableEq I] (s : Finset I) (b : I → ℤ)
    (a : ℤ) (ha : 2 ≤ a) (y : I) (hy : y ∈ s) (h : a - b y = 1)
    (counts : ∑ i ∈ s, b i = 2 * (a-1))
    (small : ∀ i ∈ s, b i = 0 ∨ b i = 1) :
    a = 2 ∧ b y = 1 ∧ ∃ j ∈ s, j ≠ y ∧ b j = 1 ∧
        ∀ i ∈ s, i ≠ y → i ≠ j → b i = 0 := by
  have e := small y hy
  have ha2 : a = 2 := by omega
  have hy1 : b y = 1 := by omega
  have cnt : ∑ i ∈ s.erase y, b i = 1 := by
    have m := add_sum_erase s b hy
    omega
  obtain ⟨j,hj,h0⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i ∈ s.erase y, b i ≠ 0 by omega)
  have jt := mem_erase.mp hj
  have hj1 := (small j jt.2).resolve_left h0
  have rem : ∑ i ∈ (s.erase y).erase j, b i = 0 := by
    have m := add_sum_erase _ b hj
    omega
  have pos : ∀ i ∈ (s.erase y).erase j, 0 ≤ b i := by
    intro i hi
    have e0 := small i (mem_of_mem_erase (mem_of_mem_erase hi))
    omega
  refine ⟨ha2,hy1,j,jt.2,jt.1,hj1,?_⟩
  intro i hi ne1 ne2
  exact (sum_eq_zero_iff_of_nonneg pos).mp rem i
    (mem_erase.mpr ⟨ne2,mem_erase.mpr ⟨ne1,hi⟩⟩)

theorem one_earlier (s : Finset I) (u : I → ℤ) (c : I) (m h : ℤ)
    (large : ∀ i ∈ s, u i ≤ u c) (cnt : (s.card : ℤ) = 2*m) (pos : 1 ≤ m)
    (prev : m*h < ∑ i ∈ s, u i) :
    ∃ j ∈ s, j ≠ c ∧ h < u c + u j := by
  classical
  by_contra no
  have bound : ∀ j ∈ s, j ≠ c → u c + u j ≤ h := by
    intro j hj ne
    exact le_of_not_gt (fun e => no ⟨j,hj,ne,e⟩)
  have both : ∀ j ∈ s, j ≠ c → 2 * u j ≤ h := by
    intro j hj ne
    have p := large j hj
    have q := bound j hj ne
    omega
  by_cases hc : c ∈ s
  · have ne : (s.erase c).Nonempty := by
      rw [← card_pos,card_erase_of_mem hc]
      omega
    obtain ⟨i,hi⟩ := ne
    have hi0 := mem_erase.mp hi
    have bh := bound i hi0.2 hi0.1
    let r := (s.erase c).erase i
    have sz : (r.card:ℤ) = 2*(m-1) := by
      unfold r
      rw [card_erase_of_mem hi,card_erase_of_mem hc]
      omega
    have l : ∑ j ∈ r, 2 * u j ≤ ∑ _ ∈ r, h := by
      refine sum_le_sum ?_
      intro j hj
      have hh := mem_erase.mp (mem_of_mem_erase hj)
      exact both j hh.2 hh.1
    rw [← mul_sum,sum_const,nsmul_eq_mul,sz,
        show 2*(m-1)*h = 2*(m*h)-2*h by ring] at l
    have e := add_sum_erase s u hc
    have f := add_sum_erase _ u hi
    unfold r at l
    omega
  have l : ∑ j ∈ s, 2 * u j ≤ ∑ _ ∈ s, h :=
    sum_le_sum fun j hj => both j hj (by intro k; exact hc (k ▸ hj))
  rw [← mul_sum,sum_const,nsmul_eq_mul,cnt,mul_assoc] at l
  omega

end BeilinsonSoule.Plane
