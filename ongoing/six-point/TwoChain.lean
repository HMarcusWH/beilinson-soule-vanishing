import TwoPure
import PlaneCircuits

/-!
A two-term rank-five test on ordinary cycles. Its obstruction is exactly the degree-four weight-two quotient.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.TwoTerm

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton

variable {f : G →* Single F 2}

def difference (f : G →* Single F 2) : Cycle G 4 →ₗ[ℚ] Bar F 4 5 :=
  (16:ℚ) • pushCycle 4 ((SquareGL.pad F (by decide : 2 ≤ 5)).comp f) -
    pushCycle 4 ((SquareGL.pad F (by decide : 2*2 ≤ 5)).comp (tens f f))

theorem difference_size (f : G →* Single F 2) (x : Cycle G 4) :
    size (difference f x) ≤ 2*x.val.support.card := by
  rw [difference,LinearMap.sub_apply,LinearMap.smul_apply,two_mul x.val.support.card]
  exact (size_sub _ _).trans (Nat.add_le_add
    ((size_smul _ _).trans (map_bound _ _)) (map_bound _ _))

theorem stable_induced (f : G →* Single F n) (x : Cycle G d) :
    stable F d n (pushCycle d f x) = induced f (cl d x) := rfl

theorem difference_class (f : G →* Single F 2) (x : Cycle G 4) :
    stable F 4 5 (difference f x) =
    (16:ℚ) • induced f (cl 4 x) - induced (tens f f) (cl 4 x) := by
  rw [difference,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,
    stable_induced,stable_induced,induced_pad,induced_pad]

theorem difference_iff [Infinite F] (hf : Special f) (x : Cycle G 4) :
    (difference f x).val ∈ Boundary _ 4 ↔ detect 2 f (cl 4 x) = 0 := by
  rw [← dies_fixed (by decide) (by decide),dies_iff,difference_class,pure_iff hf]

def Test (F : Type) [Field F] : Prop :=
  ∀ x : Cycle (SGroup F 2) 4, (difference (SGroup F 2).subtype x).val ∈ Boundary _ 4

theorem four_iff (F : Type) [Field F] [IsAlgClosed F] :
    Vanishes F 2 4 ↔ Test F := by
  constructor
  · intro h x
    rw [difference_iff (fun a => a.property)]
    by_contra ht
    exact ((seen_iff (by decide)).mpr ⟨_,seen_rep ht⟩) h
  intro h
  rw [Plane.test_two_iff]
  intro m x _ _ _
  rw [result_iff (by decide) (by decide)]
  exact (difference_iff (fun a => a.property) x).mp (h x)

#print axioms difference_size
#print axioms stable_induced
#print axioms difference_class
#print axioms difference_iff
#print axioms four_iff

end WeightProof.TwoTerm
