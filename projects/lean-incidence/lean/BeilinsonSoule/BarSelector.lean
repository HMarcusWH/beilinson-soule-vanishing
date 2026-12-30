module

public import BeilinsonSoule.BarUniform
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-!
A selector is applied to the entire primitive. No assumption on weights,
ranks or fields is needed. The block and exterior selector is an instance
with n squared homomorphisms in degree n.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar

open Finset

universe u v w

variable {G : Type u} [Group G] {H : Type v} [Group H] {I : Type w}
  {m N L : ℕ}

def select (s : Finset I) (f : I → G →* H) (c : I → ℚ) (z : Chain G) :=
  ∑ i ∈ s, c i • push (f i) z

theorem select_solve (s : Finset I) (f : I → G →* H) (c : I → ℚ) {z h : Chain G}
    (sol : Solves N z h) : Solves N (select s f c z) (select s f c h) := by
  constructor
  · exact over_sum (fun i _ => (solves_hom sol (f i)).1.scale (c i))
  · rw [select, select, map_sum, map_sum, map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul, map_smul, map_smul, (solves_hom sol (f i)).2]

theorem select_size (s : Finset I) (f : I → G →* H) (c : I → ℚ) (h : Chain G) :
    (select s f c h).support.card ≤ s.card * h.support.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [select]
  | @insert i s hi ih =>
    rw [select, sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    have low : (c i • push (f i) h).support.card ≤ h.support.card :=
      (card_le_card Finsupp.support_smul).trans
        ((card_le_card (push_support (Subset.refl h.support) (f i))).trans card_image_le)
    exact (card_le_card Finsupp.support_add).trans
      ((card_union_le _ _).trans (Nat.add_le_add low ih))

theorem selected (p : 0 < L) (small : m < 2 ^ L) (sizeN : 96*L^4 ≤ N) :
    ∃ B, ∀ {A : Type u} [Group A] (z : Chain A), Cycle N z → z.support.card ≤ m →
      ∀ {D : Type v} [Group D] {J : Type w} (s : Finset J) (f : J → A →* D) (c : J → ℚ),
        ∃ h : Chain D, h.support.card ≤ s.card * B ∧ Solves N (select s f c z) h := by
  obtain ⟨B,h⟩ := uniform.{u} p small sizeN
  refine ⟨B, ?_⟩
  intro A _ z cy size D _ J s f c
  obtain ⟨v,le,sol⟩ := h z cy size
  exact ⟨select s f c v, (select_size s f c v).trans (Nat.mul_le_mul_left _ le),
    select_solve s f c sol⟩

/-- In degree n the block multiplicity and exterior order both run from 1 to n.
They are indexed here by two copies of Fin n, using offset 1. -/
theorem square_selector {n : ℕ} (p : 0 < L) (small : m < 2 ^ L) (sizeN : 96*L^4 ≤ n+1) :
    ∃ B, ∀ {A : Type u} [Group A] (z : Chain A), Cycle (n+1) z → z.support.card ≤ m →
      ∀ {D : Type v} [Group D] (f : Fin n × Fin n → A →* D) (c : Fin n × Fin n → ℚ),
        ∃ h : Chain D, h.support.card ≤ n^2 * B ∧ Solves (n+1) (select univ f c z) h := by
  obtain ⟨B,h⟩ := selected.{u,v,0} p small sizeN
  refine ⟨B, ?_⟩
  intro A _ z cy size D _ f c
  simpa only [card_univ, Fintype.card_prod, Fintype.card_fin, Nat.pow_two] using
    h z cy size univ f c

end BeilinsonSoule.Bar
