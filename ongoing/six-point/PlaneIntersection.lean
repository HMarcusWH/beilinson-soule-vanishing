import PlaneLine

/-!
Two projective lines always have a common point. The proof uses a single homogeneous linear equation and works in every characteristic.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Plane

open WeightProof.Frame WeightProof.Rays WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 3} {d q : ℕ}

variable {A C X Y Z : Mark F} {L J : List (Mark F)} {g t : Single F 3}

variable {B : Mark F} {s : List (Mark F) → ℚ}

theorem through_pair (ha : Point A) (hb : Point B) (he : A ≠ B) :
    ∃ r : Single F 3, On (turn r A) ∧ On (turn r B) := by
  obtain ⟨r,h1,h2⟩ := transitive_pair ha hb he
  refine ⟨r⁻¹,?_,?_⟩
  · rw [← h1,← turn_mul,mul_inv_cancel,turn_unit]
    exact on_pole (by decide)
  rw [← h2,← turn_mul,mul_inv_cancel,turn_unit]
  exact on_pole (by decide)

theorem no_three (hi : Independent A B C) (g : Single F 3) :
    ¬ (On (turn g A) ∧ On (turn g B) ∧ On (turn g C)) := by
  obtain ⟨u,hu⟩ := hi
  have hh : move (space F) (u*g) (tri F) = [turn g A,turn g B,turn g C] := by
    rw [move_mul,hu]
    rfl
  change [turn (u*g) (pole F 2),turn (u*g) (pole F 1),turn (u*g) (pole F 0)] = _ at hh
  simp only [List.cons.injEq,and_true] at hh
  rw [← hh.1,← hh.2.1,← hh.2.2,turn_pole,turn_pole,turn_pole,on_iff,on_iff,on_iff]
  rintro ⟨h2,h1,h0⟩
  have he : ((u*g)⁻¹ * (u*g)).val 0 0 = 0 := by
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_three]
    simp [h2,h1,h0]
  simp at he

theorem crossing (g : Single F 3) : ∃ v : Vec F 3, v ≠ 0 ∧ v 0 = 0 ∧ rowAct g v 0 = 0 := by
  by_cases h : g.val 1 0 = 0
  · refine ⟨axis F 1,?_,by simp [axis_entry],(axis_row g 1 0).trans h⟩
    intro he
    have := congrFun he 1
    simp [axis_entry] at this
  let v : Vec F 3 := ![0,g.val 2 0,-g.val 1 0]
  refine ⟨v,?_,rfl,?_⟩
  · intro he
    have := congrFun he 2
    exact h (neg_eq_zero.mp this)
  rw [rowAct,vecMul,dotProduct,Fin.sum_univ_three]
  change 0 * g.val 0 0 + g.val 2 0 * g.val 1 0 + -g.val 1 0 * g.val 2 0 = 0
  ring

theorem meet_lines (g t : Single F 3) :
    ∃ Z : Mark F, Point Z ∧ On (turn g Z) ∧ On (turn t Z) := by
  obtain ⟨v,hv,h0,ht⟩ := crossing (g⁻¹*t)
  refine ⟨turn g⁻¹ (lineOf v),turn_point _ ⟨v,hv,rfl⟩,?_,?_⟩
  · rw [← turn_mul,inv_mul_cancel,turn_unit,on_iff]
    exact h0
  rw [← turn_mul,turn_line,on_iff]
  exact ht

#print axioms through_pair
#print axioms no_three
#print axioms crossing
#print axioms meet_lines

end WeightProof.Plane
