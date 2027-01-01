import PoleConstant

/-!
The constant action splits into the defining representation, a fixed block and a line.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open PolyRep Stable
open Matrix Polynomial WeightProof.Integral WeightProof.Polar

variable {m : ℕ}


def basePart (F : Type) [Field F] (m : ℕ) : Single F m →* Single F (m+m) :=
  join (MonoidHom.id _) 1

def diagPart (g : Single F m) : Matrix (Tags m) (Tags m) F :=
  correct (basePart F m g)

def constantUnit (F : Type) [Field F] (m : ℕ) :
    Single F m →* (Board F (Tags m))ˣ :=
  MonoidHom.toHomUnits ({
    toFun := fun g : Single F m => coefficient (diagPart g)
    map_one' := by rw [diagPart,map_one,correct_one,coefficient_one]
    map_mul' := by intro x y; rw [diagPart,diagPart,diagPart,map_mul,correct_mul,coefficient_mul]
    } : Single F m →* Board F (Tags m))

def convertGL (F : Type) [Field F] (m : ℕ) :
    Single F m →* (Module.End F (Fin m → F))ˣ :=
  Units.map (Matrix.toLinAlgEquiv'.toMonoidHom)

theorem convert_apply (g : Single F m) (v : Fin m → F) (i : Fin m) :
    (convertGL F m g).val v i = ∑ j, g.val i j * v j := rfl

theorem const_apply (g : Single F m) :
    (constantUnit F m g).val = coefficient (diagPart g) := rfl

theorem sum_tags {A : Type} [AddCommMonoid A] (f : Tags m → A) :
    ∑ i, f i = (∑ i, f (lo i)) + (∑ i, f (hi i)) + f (tip m) := by
  rw [Fintype.sum_sum_type,Fin.sum_univ_add]
  simp [lo,hi,tip]

theorem const_low (g : Single F m) (x : Full F m) (n : ℕ) :
    low ((constantUnit F m g).val x) n = (convertGL F m g).val (low x n) := by
  funext i
  rw [const_apply,low,coefficient_coeff,sum_tags,convert_apply]
  simp [-Fin.natAdd_eq_addNat,diagPart,correct,basePart,lo,hi,tip,join_LL,join_LR,low]

theorem const_high (g : Single F m) (x : Full F m) (n : ℕ) :
    high ((constantUnit F m g).val x) n = high x n := by
  funext i
  rw [const_apply,high,coefficient_coeff,sum_tags]
  simp [-Fin.natAdd_eq_addNat,diagPart,correct,basePart,lo,hi,tip,join_RL,join_RR,high,one_apply]

theorem const_tip (g : Single F m) (x : Full F m) :
    (constantUnit F m g).val x (tip m) = C ((basePart F m g).val.det⁻¹) * x (tip m) := by
  rw [const_apply,coefficient_apply,sum_tags]
  simp [diagPart,correct,lo,hi,tip]

#print axioms convert_apply
#print axioms const_apply
#print axioms sum_tags
#print axioms const_low
#print axioms const_high
#print axioms const_tip

end WeightProof.Pole
