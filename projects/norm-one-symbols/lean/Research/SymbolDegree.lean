module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Ring

/-! Degree accounting for normalized affine pentads. A pair of
polynomials represents the raw fraction before removing common factors. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.SymbolDegree

open Polynomial

variable {k : Type} [Field k]

def affine (a b : k) : k[X] := C a + C (b-a)*X

def flip (P : k[X]) := P.comp (1-X)

def degreeAtMost (P Q : k[X]) (n : ℕ) :=
  (P * flip Q).natDegree ≤ n ∧ (Q * flip P).natDegree ≤ n

theorem affine_zero (a b : k) : (affine a b).eval 0 = a := by
  simp [affine]

theorem affine_one (a b : k) : (affine a b).eval 1 = b := by
  simp [affine]

theorem constant (a : k) : affine a a = C a := by simp [affine]

theorem linear (a b : k) : (affine a b).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  apply max_le (by simp)
  exact natDegree_mul_le.trans (by simp)

theorem flip_le (P : k[X]) : (flip P).natDegree ≤ P.natDegree := by
  have h : (1-X : k[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  rw [flip,natDegree_comp]
  simpa using Nat.mul_le_mul_left P.natDegree h

theorem estimate (P Q : k[X]) (m n : ℕ) (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ n) :
    degreeAtMost P Q (m+n) := by
  constructor
  · exact natDegree_mul_le.trans (Nat.add_le_add hp ((flip_le Q).trans hq))
  · rw [Nat.add_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add hq ((flip_le P).trans hp))

theorem quadratic (P Q : k[X]) (hp : P.natDegree ≤ 1) (hq : Q.natDegree ≤ 1) :
    degreeAtMost P Q 2 ∧ degreeAtMost (Q-P) Q 2 ∧ degreeAtMost (Q-P) P 2 := by
  have hl := (natDegree_sub_le Q P).trans (max_le hq hp)
  exact ⟨estimate P Q 1 1 hp hq,estimate _ Q 1 1 hl hq,estimate _ P 1 1 hl hp⟩

theorem cross_diff (u v : k[X]) : u*(1-v) - v*(1-u) = u-v := by ring

theorem top_term (u v : k[X]) (hu : u.natDegree ≤ 1) (hv : v.natDegree ≤ 1) :
    degreeAtMost (v*(1-u)) (u*(1-v)) 4 ∧
    degreeAtMost (u-v) (v*(1-u)) 3 ∧ degreeAtMost (u-v) (u*(1-v)) 3 := by
  have hq : (u*(1-v)).natDegree ≤ 2 :=
    natDegree_mul_le.trans (Nat.add_le_add hu ((natDegree_sub_le _ _).trans (max_le (by simp) hv)))
  have hp : (v*(1-u)).natDegree ≤ 2 :=
    natDegree_mul_le.trans (Nat.add_le_add hv ((natDegree_sub_le _ _).trans (max_le (by simp) hu)))
  have hl := (natDegree_sub_le u v).trans (max_le hu hv)
  exact ⟨estimate _ _ 2 2 hp hq,estimate _ _ 1 2 hl hp,estimate _ _ 1 2 hl hq⟩

theorem one_constant (a : k) (v : k[X]) (hv : v.natDegree ≤ 1) :
    degreeAtMost (v*(1-C a)) (C a*(1-v)) 2 ∧
    degreeAtMost (C a-v) (v*(1-C a)) 2 ∧ degreeAtMost (C a-v) (C a*(1-v)) 2 := by
  have hp : (v*(1-C a)).natDegree ≤ 1 := by
    refine natDegree_mul_le.trans ?_
    rw [← C_1,← map_sub]
    simpa using hv
  have hq : (C a*(1-v)).natDegree ≤ 1 := by
    refine natDegree_mul_le.trans ?_
    simp only [natDegree_C,zero_add]
    exact (natDegree_sub_le _ _).trans (max_le (by simp) hv)
  have hl : (C a-v).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le (by simp) hv)
  exact ⟨estimate _ _ 1 1 hp hq,estimate _ _ 1 1 hl hp,estimate _ _ 1 1 hl hq⟩

end BeilinsonSoule.SymbolDegree
