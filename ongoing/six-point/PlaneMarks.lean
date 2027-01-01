import RayLines
import PlaneErase

/-!
The projective plane with its full linear group. All ordered lists of distinct projective points are allowed.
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

abbrev Mark (F : Type) := Lines F 3

def space (F : Type) [Field F] : Design (Single F 3) (Lines F 3) where
  act := turn
  unit := turn_unit
  mult := turn_mul
  good := Admissible
  empty := ⟨List.nodup_nil,by simp⟩
  transport L h g := by
    refine ⟨h.1.map (turn_inj g),?_⟩
    intro A ha
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha
    exact turn_point g (h.2 B hB)
  sub hk hl := ⟨hl.1.sublist hk,fun A h => hl.2 A (hk.subset h)⟩
  turn := by
    intro L h
    apply admissible_perm _ h
    match L with
    | [] | [_] => exact List.Perm.refl _
    | a::b::t => exact List.Perm.swap _ _ _

theorem ordered (F : Type) [Field F] : Ordered (space F) :=
  fun hp => admissible_perm hp

def pole (F : Type) [Field F] (i : Fin 3) := lineOf (axis F i)

theorem pole_point (F : Type) [Field F] (i : Fin 3) : Point (pole F i) := by
  refine ⟨axis F i,?_,rfl⟩
  intro h
  have hh := congrFun h i
  simp [axis_entry] at hh


theorem poles (F : Type) [Field F] : Function.Injective (pole F) := by
  intro i j h
  by_contra hn
  obtain ⟨c,hc⟩ := line_factor (show lineOf (axis F i) = lineOf (axis F j) from h)
  have he := congrFun hc i
  simp [axis_entry,one_apply,Ne.symm hn] at he

theorem turn_pole (g : Single F 3) (i : Fin 3) :
    turn g (pole F i) = lineOf (g.val i) := by
  rw [pole,turn_line,show rowAct g (axis F i) = g.val i from funext (axis_row g i)]

theorem pole_iff (g : Single F 3) (i : Fin 3) :
    turn g (pole F i) = pole F i ↔ ∀ j, i ≠ j → g.val i j = 0 := by
  rw [turn_pole]
  constructor
  · intro he j hn
    obtain ⟨c,hc⟩ := line_factor (show lineOf (g.val i) = lineOf (axis F i) from he)
    rw [← hc]
    simp [axis_entry,one_apply,hn]
  intro hz
  have he : g.val i = g.val i i • axis F i := by
    funext j
    by_cases h : i = j
    · subst j
      simp [axis_entry]
    simp [hz j h,axis_entry,one_apply,h]
  have hi : g.val i i ≠ 0 := by
    intro ht
    have hh := congrFun (row_inj g (show rowAct g (axis F i) = rowAct g 0 by
      rw [show rowAct g (axis F i) = g.val i from funext (axis_row g i),he,ht,zero_smul]
      exact (map_zero g.val.vecMulLinear).symm)) i
    simp [axis_entry] at hh
  exact (congrArg lineOf he).trans (line_smul hi _)

theorem row_pair (hv : v ≠ 0) (hw : w ≠ 0) (he : lineOf v ≠ lineOf w) :
    LinearIndependent F ![v,w] := by
  refine (LinearIndependent.pair_iff' hv).mpr ?_
  intro c hc
  have hn : c ≠ 0 := fun h => hw (by rw [← hc,h,zero_smul])
  exact he ((line_smul hn v).symm.trans (congrArg lineOf hc))

theorem transitive_pair {A C : Mark F} (ha : Point A) (hc : Point C) (he : A ≠ C) :
    ∃ g : Single F 3, turn g (pole F 2) = A ∧ turn g (pole F 1) = C := by
  obtain ⟨v,hv,rfl⟩ := ha
  obtain ⟨w,hw,rfl⟩ := hc
  have h (i : Fin 3) : axis F i ≠ 0 := by
    intro H
    have hh := congrFun H i
    simp [axis_entry] at hh
  obtain ⟨g,hg⟩ := row_transport (row_pair (h 2) (h 1) ((poles F).ne (by decide)))
    (row_pair hv hw he)
  refine ⟨g,?_,?_⟩
  · rw [pole,turn_line]
    exact congrArg lineOf (hg 0)
  rw [pole,turn_line]
  exact congrArg lineOf (hg 1)

#print axioms ordered
#print axioms pole_point
#print axioms poles
#print axioms turn_pole
#print axioms pole_iff
#print axioms row_pair
#print axioms transitive_pair

end WeightProof.Plane
