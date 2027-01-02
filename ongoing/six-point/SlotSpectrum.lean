import SlotAction
import SlotProject

/-!
The block quotient and its kernel carry compatible doublings with positive spectrum.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Socket

variable {R : Type} [Ring R]

open WeightProof.Pass

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]


variable {a : Slot (Op F V)}

def below (ha : Good a) : Out F V →* Out F V :=
  QuotientGroup.lift (small F V) ((collapse F V).comp (move rail_blocks ha)) (by
    intro x hx
    have hu : x ∈ (collapse F V).ker := by rwa [collapse_kernel]
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply]
    have e := move_ker ha ⟨x,hu⟩
    change move rail_blocks ha x = _ at e
    rw [e]
    exact (move rail_small ha ⟨x,hu⟩).prop)

theorem below_coll (ha : Good a) (x : Big F V) :
    below ha (collapse F V x) = collapse F V (move rail_blocks ha x) := rfl

theorem below_comm (x y : Out F V) :
    below (along_good evenLane) x * below (along_good oddLane) y =
    below (along_good oddLane) y * below (along_good evenLane) x := by
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨v,rfl⟩ := onto y
  rw [below_coll,below_coll,← map_mul,← map_mul,
    move_comm rail_blocks _ _ lanes_apart]

def doubled (F V : Type) [Field F] [AddCommGroup V] [Module F V] :=
  glue (below (along_good (F := F) (V := V) evenLane)) (below (along_good oddLane))
    below_comm

theorem double_eq (x y : Big F V) :
    collapse F V (double rail_blocks (x,y)) = doubled F V (collapse F V x,collapse F V y) :=
  map_mul (collapse F V) _ _

theorem doubled_adds : Adds (doubled F V) :=
  descend_adds onto double_eq (double_adds rail_blocks)

def copies (F V : Type) [Field F] [AddCommGroup V] [Module F V] : Copies (collapse F V) where
  up := (double rail_blocks).comp (diag _)
  down := (doubled F V).comp (diag _)
  fibre := (double rail_small).comp (diag _)
  square := fun a => double_eq a a
  restrict := by
    intro x
    exact congrArg₂ (· * ·) (move_ker (along_good evenLane) x) (move_ker (along_good oddLane) x)
  baseLaw := adds_spectrum doubled_adds
  fibreLaw := adds_spectrum (double_adds rail_small)

#print axioms below_coll
#print axioms below_comm
#print axioms double_eq
#print axioms doubled_adds

end WeightProof.Socket
