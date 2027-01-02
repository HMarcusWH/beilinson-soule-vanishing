import PolePair

/-!
Polynomial division by the coordinate is the inverse symbol. Evaluation at zero has zero symbol.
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


def dropX (F : Type) [Field F] : Oper F where
  toFun p := p.divX
  map_add' _ _ := divX_add
  map_smul' c p := by
    apply Polynomial.ext
    intro n
    simp [coeff_divX]

def front (F : Type) [Field F] : Oper F :=
  (Algebra.linearMap F (Polynomial F)).comp (lcoeff F 0)

theorem front_apply (p : Polynomial F) :
    front F p = C (p.coeff 0) := rfl

theorem tiny_front : Tiny (front F) := tiny_post _ (tiny_cod _)

theorem rep_front : Rep 0 (front F) := by
  refine ⟨0,1,one_ne_zero,by rw [map_zero,zero_mul],?_⟩
  rw [map_one,map_zero,sub_zero,one_mul]
  exact tiny_front

theorem rep_dropX : Rep ((time F)⁻¹).val (dropX F) := by
  have he : left F X * dropX F - left F 1 = -front F := by
    apply LinearMap.ext
    intro p
    rw [map_one,LinearMap.sub_apply,Module.End.mul_apply,Module.End.one_apply,
        LinearMap.neg_apply,front_apply]
    change X * p.divX - p = -C (p.coeff 0)
    have h := X_mul_divX_add p
    convert congrArg (fun y => y - p - C (p.coeff 0)) h using 1 <;> abel
  refine ⟨1,X,X_ne_zero,?_,?_⟩
  · rw [map_one]
    exact (time F).inv_val.symm
  rw [he]
  exact tiny_neg tiny_front

theorem rep_indicator {k : Kt F} {f : Oper F} (h : Rep k f) (p : Prop) [Decidable p] :
    Rep (if p then k else 0) (if p then f else 0) := by
  split
  · exact h
  · exact rep_zero

theorem rep_time : Rep (time F).val (left F X) := rep_left X

#print axioms front_apply
#print axioms tiny_front
#print axioms rep_front
#print axioms rep_dropX
#print axioms rep_indicator
#print axioms rep_time

end WeightProof.Pole
