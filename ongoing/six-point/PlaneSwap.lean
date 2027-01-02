import PlanePairs

/-!
Coordinate transpositions fix the inverse-transpose operation and centralize the required smaller tori.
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

variable {i j : Fin 3}

def Reverses (t : Single F 3) (i j : Fin 3) : Prop :=
  ∀ x k, rowAct t x k = x (Equiv.swap i j k)

theorem swap_exists (F : Type) [Field F] (i j : Fin 3) :
    ∃ t : Single F 3, Reverses t i j := by
  let r : Vec F 3 →ₗ[F] Vec F 3 :=
    { toFun := fun x k => x (Equiv.swap i j k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Involutive r := fun x => funext fun k =>
    congrArg x (Equiv.swap_apply_self i j k)
  let e : Vec F 3 ≃ₗ[F] Vec F 3 := {r with invFun := r,left_inv := hi,right_inv := hi}
  obtain ⟨t,ht⟩ := rows_unit e
  exact ⟨t,fun x k => congrFun (ht x) k⟩

theorem swap_entry (h : Reverses t i j) (k l : Fin 3) :
    t.val k l = if k = Equiv.swap i j l then 1 else 0 := by
  rw [← axis_row,h,axis_entry,one_apply]

theorem swap_eq (i j k l : Fin 3) :
    k = Equiv.swap i j l ↔ Equiv.swap i j k = l := by
  rw [← (Equiv.swap i j).injective.eq_iff (a := k) (b := Equiv.swap i j l),
    Equiv.swap_apply_self]

theorem swap_pole (h : Reverses t i j) (k : Fin 3) :
    turn t (pole F k) = pole F (Equiv.swap i j k) := by
  rw [turn_pole]
  apply congrArg lineOf
  funext l
  simp only [swap_entry h,axis_entry,one_apply,swap_eq i j k l]

theorem swap_inv (h : Reverses t i j) : t⁻¹ = t := by
  have he : t*t = 1 := by
    apply Units.ext
    ext k l
    rw [← axis_row,row_mul,h,h,Equiv.swap_apply_self,axis_entry,Units.val_one]
  exact inv_eq_of_mul_eq_one_right he

theorem swap_dual (h : Reverses t i j) : dual F t = t := by
  apply Units.ext
  change (t⁻¹).valᵀ = t.val
  rw [swap_inv h]
  ext k l
  simp only [transpose_apply,swap_entry h,(swap_eq i j l k).trans eq_comm]

theorem swap_normal (h : Reverses t 2 1) (z : Single F 3) (hz : z ∈ diagGroup F) :
    t*z*t⁻¹ ∈ diagGroup F := by
  have hh : move (space F) t (tri F) = [pole F 1,pole F 2,pole F 0] := by
    change [turn t _,turn t _,turn t _] = _
    simp only [swap_pole h,Equiv.swap_apply_left,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)]
  have he : z ∈ fixers (space F) (move (space F) t (tri F)) := by
    rw [hh,fixers_perm _ (List.Perm.swap _ _ _)]
    exact hz
  change move (space F) z _ = _ at he
  change move (space F) _ (tri F) = _
  rw [move_mul,move_mul,he,← move_mul,mul_inv_cancel,move_one]

theorem diag_row (hg : g ∈ diagGroup F) (v : Vec F 3) (k : Fin 3) :
    rowAct g v k = v k * g.val k k := by
  rw [rowAct,vecMul,dotProduct,Finset.sum_eq_single k]
  · intro l _ hl
    rw [(diag_iff g).mp hg l k hl,mul_zero]
  simp

theorem swap_comm (h : Reverses t i j) (hg : g ∈ diagGroup F)
    (he : g.val i i = g.val j j) : g*t = t*g := by
  apply Units.ext
  ext k l
  rw [← axis_row,← axis_row,row_mul,row_mul,h,diag_row hg,diag_row hg,h]
  by_cases hl : l = i
  · rw [hl,Equiv.swap_apply_left,he]
  by_cases hl' : l = j
  · rw [hl',Equiv.swap_apply_right,he]
  rw [Equiv.swap_apply_of_ne_of_ne hl hl']

theorem starts (h : Reverses t 2 1) :
    StartData (space F) (pole F 2) (pole F 1) (dual F) (diagGroup F) (levi F) t := by
  refine ⟨ordered F,pole_first F,pole_pair F,dual_dual F,levi_stable F,
    point_retract F,diag_le F,pair_carries F _,diag_comm,dual_diag,swap_dual h,?_,swap_normal h⟩
  change [turn t (pole F 2)] = _
  rw [swap_pole h,Equiv.swap_apply_left]

#print axioms swap_exists
#print axioms swap_entry
#print axioms swap_eq
#print axioms swap_pole
#print axioms swap_inv
#print axioms swap_dual
#print axioms swap_normal
#print axioms diag_row
#print axioms swap_comm
#print axioms starts

end WeightProof.Plane
