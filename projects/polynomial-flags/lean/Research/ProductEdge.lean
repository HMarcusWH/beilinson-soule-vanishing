module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card

/-!
Length bounds after removing the constants from the first slot of a
two-sided bar construction, and the generalized eigenspace argument.
The existence of the comparison spectral sequence is external.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.ReducedEdge

open Finset

variable {ι : Type} (s : Finset ι) (wt deg : ι → ℕ)

theorem lower_slot (hw : ∀ i ∈ s, 0 < wt i) (hs : 2 ≤ s.card) (i : ι) (hi : i ∈ s) :
    wt i < ∑ j ∈ s, wt j := by
  classical
  have hc : (s.erase i).Nonempty := by
    rw [← card_pos,card_erase_of_mem hi]
    omega
  have h := Finset.sum_pos (s := s.erase i)
    (fun j hj => hw j (mem_of_mem_erase hj)) hc
  rw [← add_sum_erase s wt hi]
  omega

theorem internal (hw : ∀ i ∈ s, 0 < wt i) (hs : 2 ≤ s.card)
    (hl : ∀ i ∈ s, wt i < ∑ j ∈ s, wt j → deg i < 2 * wt i) :
    (∑ i ∈ s, deg i) + s.card ≤ 2 * ∑ i ∈ s, wt i := by
  have h := sum_le_sum (s := s)
    (fun i hi => show deg i + 1 ≤ 2 * wt i from hl i hi (lower_slot s wt hw hs i hi))
  simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum] using h

theorem no_contribution (p q n : ℕ)
    (hw : ∀ i ∈ s, 0 < wt i) (hs : s.card = p+1) (hp : 0 < p)
    (hq : ∑ i ∈ s, wt i = q) (hn : 2*q ≤ n)
    (hl : ∀ i ∈ s, wt i < q → deg i < 2 * wt i) :
    (∑ i ∈ s, deg i) + p < n ∧ (∑ i ∈ s, deg i) + p < n+1 := by
  subst q
  have h := internal s wt deg hw (by omega) hl
  omega

variable {k C F : Type} [Field k] [AddCommGroup C] [Module k C]
    [AddCommGroup F] [Module k F]

/-- L is the difference of the operation and the chosen scalar. -/
structure Edge (k C F : Type) [Field k] [AddCommGroup C] [Module k C]
    [AddCommGroup F] [Module k F] where
  map : C →ₗ[k] F
  L : F →ₗ[k] F
  filt : ℕ → Submodule k F
  zero : filt 0 = LinearMap.range map
  injective : Function.Injective map
  vanish : ∀ c, L (map c) = 0
  exhaustive : ∀ x, ∃ i, x ∈ filt i
  increasing : ∀ i, filt i ≤ filt (i+1)
  descend : ∀ i x, x ∈ filt (i+1) → L x ∈ filt i → x ∈ filt i

variable (E : Edge k C F)

theorem descend_once {x : F} (h : E.L x ∈ E.filt 0) : x ∈ E.filt 0 := by
  obtain ⟨i,hi⟩ := E.exhaustive x
  have hm : ∀ i, E.filt 0 ≤ E.filt i := by
    intro j y hy
    induction j with
    | zero => exact hy
    | succ j ih =>
      exact E.increasing j ih
  induction i with
  | zero => exact hi
  | succ i ih => exact ih (E.descend i x hi (hm i h))

theorem primary (x : F) :
    (∃ n : ℕ, (E.L ^ n) x = 0) ↔ x ∈ LinearMap.range E.map := by
  constructor
  · rintro ⟨n,h⟩
    rw [← E.zero]
    induction n generalizing x with
    | zero =>
      have e : x = 0 := by simpa using h
      rw [e]
      exact zero_mem _
    | succ n ih =>
      apply descend_once E
      apply ih (E.L x)
      simpa only [pow_succ,Module.End.mul_apply] using h
  · rintro ⟨c,rfl⟩
    exact ⟨1,by simpa using E.vanish c⟩

theorem lift_unique (x : F) (h : ∃ n : ℕ, (E.L ^ n) x = 0) :
    ∃! c, E.map c = x := by
  obtain ⟨c,hc⟩ := (primary E x).mp h
  exact ⟨c,hc,fun c' h' => E.injective (h'.trans hc.symm)⟩

theorem primary_is_pure (x : F) (h : ∃ n : ℕ, (E.L ^ n) x = 0) :
    E.L x = 0 := by
  obtain ⟨c,rfl⟩ := (primary E x).mp h
  exact E.vanish c

end BeilinsonSoule.ReducedEdge
