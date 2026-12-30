module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import BeilinsonSoule.AngleCochain

/-!
Two strict descent steps for projective lists with a fixed point and
two swapped pairs. At a transcendental parameter a square generates a
proper subfield. At fixed field the two possible forward moves on
an edge cannot return. The latter fact is proved by specializing a
polynomial identity at 1.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Farey

open Finset IntermediateField Polynomial

variable {F : Type*} [Field F] [CharZero F]

def sub (x : F) := IntermediateField.adjoin ℚ ({x} : Set F)

theorem sub_le {x y : F} (h : x ∈ sub y) : sub x ≤ sub y :=
  IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr h)

theorem mem (x : F) : x ∈ sub x := IntermediateField.mem_adjoin_simple_self ℚ x

theorem sub_sq (x : F) (hx : Transcendental ℚ x) : sub (x^2) < sub x := by
  refine lt_of_le_not_ge (sub_le (pow_mem (mem x) _)) ?_
  intro h
  have hm : x ∈ IntermediateField.adjoin ℚ ({x^2} : Set F) := h (mem x)
  obtain ⟨p,q,e⟩ := (mem_adjoin_simple_iff ℚ x).mp hm
  have hn : aeval (x^2) q ≠ 0 := by
    intro hz
    rw [hz,div_zero] at e
    exact hx.ne_zero e
  have eq : X * (q.comp (X^2)) = p.comp (X^2) := by
    apply (transcendental_iff_injective.mp hx)
    simpa [aeval_comp] using (eq_div_iff hn).mp e
  have f := congrArg (aeval (-x)) eq
  simp [aeval_comp] at f
  have eq' := (eq_div_iff hn).mp e
  rw [← eq'] at f
  have u : -x = x := mul_right_cancel₀ hn (by rw [neg_mul]; exact f)
  exact hx.ne_zero (by linear_combination -u / 2)

def Step (x y : F) := y = x+1 ∨ y = x⁻¹+1

theorem step_sub {x y : F} (e : Step x y) : sub x = sub y := by
  apply le_antisymm
  · apply sub_le
    rcases e with rfl|rfl
    · simpa using sub_mem (mem (x+1)) (one_mem _)
    · simpa using inv_mem (sub_mem (mem (x⁻¹+1)) (one_mem _))
  · apply sub_le
    rcases e with rfl|rfl
    · exact add_mem (mem x) (one_mem _)
    · exact add_mem (inv_mem (mem x)) (one_mem _)

def Witness (x y : F) := ∃ p q : ℚ[X], 0 < q.eval 1 ∧ q.eval 1 < p.eval 1 ∧
  aeval x p = y * aeval x q

theorem witness_step {x y z : F} (hx : Transcendental ℚ x) (p q : ℚ[X])
    (hp : 0 < p.eval 1) (hq : 0 < q.eval 1) (eq : aeval x p = y * aeval x q)
    (s : Step y z) : Witness x z := by
  rcases s with rfl|rfl
  · refine ⟨p+q,q,hq,by simpa using hp,?_⟩
    rw [map_add,eq,add_mul,one_mul]
  · have ne : y ≠ 0 := by
      intro hy
      rw [hy,zero_mul,← map_zero (aeval x : ℚ[X] →ₐ[ℚ] F)] at eq
      have ez := (transcendental_iff_injective.mp hx) eq
      simp [ez] at hp
    refine ⟨q+p,p,hp,by simpa using hq,?_⟩
    rw [map_add,add_mul,one_mul,eq,inv_mul_cancel_left₀ ne]

theorem path {x y : F} (hx : Transcendental ℚ x)
    (s : Relation.TransGen Step x y) : Witness x y := by
  induction s with
  | single h => exact witness_step hx X 1 (by simp) (by simp) (by simp) h
  | tail h s ih =>
    obtain ⟨p,q,hq,hp,eq⟩ := ih
    exact witness_step hx p q (hq.trans hp) hq eq s

theorem no_return {x : F} (hx : Transcendental ℚ x) :
    ¬Relation.TransGen Step x x := by
  intro h
  obtain ⟨p,q,_,hp,eq⟩ := path hx h
  have e : p = X*q := (transcendental_iff_injective.mp hx) (by simpa using eq)
  simp [e] at hp

def Above (x y : F) := sub x < sub y ∨ Relation.TransGen Step x y

theorem path_equal {x y : F} (h : Relation.TransGen Step x y) : sub x = sub y := by
  induction h with
  | single s => exact step_sub s
  | tail _ s ih => exact ih.trans (step_sub s)

theorem higher {x y z : F} (h : Above x y) (k : Above y z) : Above x z := by
  rcases h with a|a <;> rcases k with b|b
  · exact Or.inl (lt_trans a b)
  · exact Or.inl (by rw [← path_equal b]; exact a)
  · exact Or.inl (by rw [path_equal a]; exact b)
  · exact Or.inr (a.trans b)

theorem irreflexive {x : F} (h : Transcendental ℚ x) : ¬Above x x := by
  rintro (a|a)
  · exact lt_irrefl _ a
  · exact no_return h a

theorem terminal (s : Finset F) (ne : s.Nonempty) (ht : ∀ x ∈ s, Transcendental ℚ x) :
    ∃ x ∈ s, ∀ y ∈ s, ¬Above x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ne
  | @insert a s _ ih =>
    by_cases h : s.Nonempty
    · obtain ⟨x,hx,max⟩ := ih h fun y hy => ht y (mem_insert_of_mem hy)
      by_cases m : Above x a
      · refine ⟨a,mem_insert_self ..,?_⟩
        intro y hy k
        rcases mem_insert.mp hy with rfl|e
        · exact irreflexive (ht _ hy) k
        · exact max y e (higher m k)
      · refine ⟨x,mem_insert_of_mem hx,?_⟩
        intro y hy k
        rcases mem_insert.mp hy with rfl|e
        · exact m k
        · exact max y e k
    · have r := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      simp only [insert_empty_eq,mem_singleton] at *
      exact ⟨a,rfl,by intro y hy; subst y; exact irreflexive (ht a rfl)⟩

end BeilinsonSoule.Farey
