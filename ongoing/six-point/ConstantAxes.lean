import ConstantSimple
import FrameBasis

/-!
Transport a basis on a minimal invariant piece to the first coordinate axes.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Constants

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


theorem column_axes {x : Fin m → Vec F (m+n)} (h : LinearIndependent F x) :
    ∃ b : Single F (m+n), ∀ i, b.val *ᵥ x i = Pi.single (i.castAdd n) 1 := by
  obtain ⟨a,ha⟩ := row_transport h
    ((Pi.basisFun F (Fin (m+n))).linearIndependent.comp (Fin.castAdd n)
      (Fin.castAdd_injective _ _))
  have hl : a.valᵀ * (a⁻¹).valᵀ = 1 := by
    rw [← transpose_mul,Units.inv_mul,transpose_one]
  have hr : (a⁻¹).valᵀ * a.valᵀ = 1 := by
    rw [← transpose_mul,Units.mul_inv,transpose_one]
  refine ⟨⟨a.valᵀ,(a⁻¹).valᵀ,hl,hr⟩,fun i => ?_⟩
  change a.valᵀ *ᵥ _ = _
  rw [mulVec_transpose]
  exact (ha i).trans (Pi.basisFun_apply _ _ _)

variable [Algebra k F] {L : Submodule k (Vec F (m+n))}
    {e : Basis (Fin m) k L} {b : Single F (m+n)}

def OnAxes (b : Single F (m+n)) (e : Basis (Fin m) k L) : Prop :=
  ∀ i, b.val *ᵥ (e i).val = Pi.single (i.castAdd n) 1

theorem on_axes (hb : OnAxes b e) (x : L) :
    b.val *ᵥ x.val = ∑ i, algebraMap k F (e.repr x i) •
        (Pi.single (i.castAdd n) 1 : Vec F (m+n)) := by
  unfold OnAxes at hb
  have he := congrArg (fun v : L => b.val *ᵥ v.val) (e.sum_repr x)
  simp only [AddSubmonoidClass.coe_finsetSum,SetLike.val_smul,mulVec_sum,mulVec_smul,hb] at he
  rw [← he]
  exact Finset.sum_congr rfl fun i _ =>
    (IsScalarTower.algebraMap_smul F (e.repr x i) (Pi.single (i.castAdd n) 1 : Vec F (m+n))).symm

#print axioms column_axes
#print axioms on_axes

end WeightProof.Constants
