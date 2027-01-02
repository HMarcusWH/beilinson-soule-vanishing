import RayMarks

/-!
Coordinates on the projective line, with a supply of points outside every finite set.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Rays

open WeightProof.Frame WeightProof.OneCycle WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 2} {k d : ℕ}

def pole (F : Type) [Field F] (i : Fin 2) := lineOf (axis F i)

theorem pole_point (F : Type) [Field F] (i : Fin 2) : Point (pole F i) := by
  refine ⟨axis F i,?_,rfl⟩
  intro h
  have hh := congrFun h i
  simp [axis_entry] at hh

theorem poles (F : Type) [Field F] : pole F 1 ≠ pole F 0 := by
  intro h
  obtain ⟨c,hc⟩ := line_factor (show lineOf (axis F (1 : Fin 2)) = lineOf (axis F 0) from h)
  have he := congrFun hc 1
  simp [axis_entry,one_apply] at he

theorem pole_of_zero (hv : v ≠ 0) {i j : Fin 2} (hne : i ≠ j) (hj : v j = 0) :
    lineOf v = pole F i := by
  have hh (k : Fin 2) : k = i ∨ k = j := by omega
  have he : v i • axis F i = v := by
    funext k
    rcases hh k with rfl|rfl <;> simp [axis_entry,one_apply,hne,hj]
  have hi : v i ≠ 0 := fun h => hv (by rw [← he,h,zero_smul])
  exact (congrArg lineOf he.symm).trans (line_smul hi _)

theorem turn_pole (g : Single F 2) (i : Fin 2) : turn g (pole F i) = lineOf (g.val i) := by
  rw [pole,turn_line,show rowAct g (axis F i) = g.val i from funext (axis_row g i)]

theorem pole_stable (g : Single F 2) {i j : Fin 2} (h : i ≠ j) :
    turn g (pole F i) = pole F i ↔ g.val i j = 0 := by
  rw [turn_pole]
  constructor
  · intro he
    obtain ⟨c,hc⟩ := line_factor (show lineOf (g.val i) = lineOf (axis F i) from he)
    have hh := congrFun hc j
    rw [← hh]
    simp [axis_entry,one_apply,h]
  intro hz
  have hh : g.val i ≠ 0 := by
    have hg : rowAct g (axis F i) ≠ rowAct g 0 :=
      (row_inj g).ne (by intro ht; have := congrFun ht i; simp [axis_entry] at this)
    rwa [show rowAct g (axis F i) = g.val i from funext (axis_row g i),
      show rowAct g 0 = 0 from map_zero g.val.vecMulLinear] at hg
  exact pole_of_zero hh h hz

def affine (x : F) : Vec F 2 := fun i => if i = 0 then 1 else x

theorem affine_point (x : F) : Point (lineOf (affine x)) := by
  refine ⟨_,?_,rfl⟩
  intro he
  have hh := congrFun he 0
  simp [affine] at hh

theorem affine_line (F : Type) [Field F] : Function.Injective (fun x : F => lineOf (affine x)) := by
  intro x y he
  obtain ⟨c,hc⟩ := line_factor he
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [affine] at h0
  simpa [affine,h0] using h1.symm

theorem plane_room (F : Type) [Field F] [Infinite F] (d : ℕ) : room (plane F) d := by
  intro S
  let T := S.biUnion List.toFinset
  have hi := Set.infinite_range_of_injective (affine_line F)
  obtain ⟨A,⟨x,rfl⟩,ha⟩ := hi.exists_notMem_finset T
  refine ⟨lineOf (affine x),fun L hL h _ => ?_⟩
  change Admissible L at h
  have hn : lineOf (affine x) ∉ L := fun ht =>
    ha (Finset.mem_biUnion.mpr ⟨L,hL,List.mem_toFinset.mpr ht⟩)
  refine ⟨List.nodup_cons.mpr ⟨hn,h.1⟩,?_⟩
  intro A hA
  rcases List.mem_cons.mp hA with rfl|he
  · exact affine_point x
  exact h.2 A he

#print axioms pole_point
#print axioms poles
#print axioms pole_of_zero
#print axioms turn_pole
#print axioms pole_stable
#print axioms affine_point
#print axioms affine_line
#print axioms plane_room

end WeightProof.Rays
