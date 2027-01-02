import PaintDual
import RayLines

/-!
Use actual one-dimensional subspaces for projective labels. The admissibility condition requires distinct lines.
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

abbrev Label (F : Type) := Lines F 2

def plane (F : Type) [Field F] : Design (SGroup F 2) (Label F) where
  act g := turn g.val
  unit := turn_unit
  mult g h := turn_mul g.val h.val
  good := Admissible
  empty := ⟨List.nodup_nil,by simp⟩
  transport L h g := by
    refine ⟨h.1.map (turn_inj g.val),?_⟩
    intro A ha
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha
    exact turn_point g.val (h.2 B hB)
  sub hk hl := ⟨hl.1.sublist hk,fun A h => hl.2 A (hk.subset h)⟩
  turn := by
    intro L h
    apply admissible_perm _ h
    match L with
    | [] | [_] => exact List.Perm.refl _
    | a::b::t => exact List.Perm.swap _ _ _

theorem plane_ordered (F : Type) [Field F] : Ordered (plane F) :=
  fun hp => admissible_perm hp

#print axioms plane_ordered

end WeightProof.Rays
