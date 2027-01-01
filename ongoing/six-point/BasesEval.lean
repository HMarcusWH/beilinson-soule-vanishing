import BasesSystem

/-!
Pairing normalized closed cochains against ordinary group homology.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Bases

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


variable {u : Maps (Disc F d)} {L : List (Port F G)}

def Z (F : Type) [Field F] (p d : ℕ) : Submodule ℚ (Maps (Disc F d)) :=
  Ribbon.Row _ p ⊓ LinearMap.ker (up F d)

def evaluate (p d : ℕ) (L : List (Port F G)) :
    Z F p d →ₗ[ℚ] Frame.Form G where
  toFun f := lin (value L f.val)
  map_add' f g := by
    apply LinearMap.ext
    intro x
    rw [expand x]
    simp only [map_sum,map_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [LinearMap.add_apply,lin_one,lin_one,lin_one,value,value,value]
    split <;> simp
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    rw [expand x]
    simp only [map_sum,map_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [LinearMap.smul_apply,lin_one,lin_one,value,value]
    split <;> simp

theorem eval_closed (L : List (Port F G)) (h : up F d u = 0) (x : Chain G) :
    lin (value L u) (bd x) = 0 := by
  rw [bd_eq,global_N (lin_global (value_move _ _))]
  exact lin_closed (value_empty _ _) (value_closed _ h) x

def descend (L : List (Port F G)) (h : up F d u = 0) : Hom G d →ₗ[ℚ] ℚ :=
  (Reln G d).liftQ ((lin (value L u)).comp (Slat.Cycle G d).subtype) (by
    intro y hy
    obtain ⟨x,_,he⟩ := show y.val ∈ Boundary G d from hy
    change lin (value L u) y.val = 0
    rw [← he]
    exact eval_closed L h _)

theorem descend_cl (L : List (Port F G)) (h : up F d u = 0) (x : Slat.Cycle G d) :
    descend L h (cl d x) = lin (value L u) x.val := rfl

abbrev Dual (F : Type) [Field F] (p d : ℕ) := Z F p d →ₗ[ℚ] ℚ

def against (p d : ℕ) (L : List (Port F G)) : Hom G d →ₗ[ℚ] Dual F p d :=
  LinearMap.flip
    (show Z F p d →ₗ[ℚ] Hom G d →ₗ[ℚ] ℚ from
      { toFun := fun f => descend L f.property.2
        map_add' := by
          intro f g
          apply LinearMap.ext
          intro z
          obtain ⟨x,rfl⟩ := cl_surj d z
          exact DFunLike.congr_fun (map_add (evaluate p d L) f g) x.val
        map_smul' := by
          intro c f
          apply LinearMap.ext
          intro z
          obtain ⟨x,rfl⟩ := cl_surj d z
          exact DFunLike.congr_fun (map_smul (evaluate p d L) c f) x.val })

theorem against_cl (L : List (Port F G)) (x : Slat.Cycle G d) (f : Z F p d) :
    against p d L (cl d x) f = lin (value L f.val) x.val := rfl

#print axioms eval_closed
#print axioms descend_cl
#print axioms against_cl

end WeightProof.Bases
