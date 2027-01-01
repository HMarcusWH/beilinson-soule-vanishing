import PoleCross
import TwoDiagonal

/-!
The opposite scalar blocks have cancelling first homology.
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


open WeightProof.Grid WeightProof.Polar WeightProof.Integral Stable

variable {G H L : Type} [Group G] [Group H] [Group L] {p q d m : ℕ}


open Matrix

theorem inverse_first {A : Type} [CommGroup A] (x : Hom A 1) :
    x + fwd 1 invMonoidHom x = 0 := by
  let f : A × A →* A := mulMonoidHom.comp ((MonoidHom.id A).prodMap invMonoidHom)
  have he := congrArg Subtype.val (pfwd_pair f (⟨x,prim_first x⟩ : Prim A 1))
  have hd : f.comp (Slat.diag A) = 1 := by
    refine MonoidHom.ext fun a => ?_
    exact mul_inv_cancel a
  have hl : f.comp (MonoidHom.inl A A) = MonoidHom.id A := by
    refine MonoidHom.ext fun a => ?_
    change a * (1:A)⁻¹ = a
    rw [inv_one,mul_one]
  have hr : f.comp (MonoidHom.inr A A) = invMonoidHom := by
    refine MonoidHom.ext fun a => ?_
    exact one_mul a⁻¹
  rw [Submodule.coe_add,coe_pfwd,coe_pfwd,coe_pfwd,hd,hl,hr,fwd_one (by decide : 0 < 1),
    LinearMap.zero_apply,fwd_id] at he
  exact he.symm

def scalarUnit (F : Type) [Field F] (m : ℕ) : Fˣ →* Single F m :=
  GeneralLinearGroup.scalar (Fin m)

theorem tandem_only (F : Type) [Field F] (m : ℕ) :
    (tandem F m).comp (MonoidHom.inl _ _) =
      join (scalarUnit (Kt F) m) ((scalarUnit (Kt F) m).comp invMonoidHom) := by
  refine MonoidHom.ext fun a => ?_
  change SquareGL.block _ _ _ (mainPart F m (a,1),reversePart F m (a,1)) = _
  rw [tandem_left,tandem_right]
  rfl

theorem marginal_symbol (x : Hom (Kt F)ˣ 1) :
    symbol ((tandem F m).comp (MonoidHom.inl _ _)) x = 0 := by
  rw [tandem_only,symbol_join (by decide),← symbol_comp,← map_add,inverse_first,map_zero]

theorem infinite_t [Infinite F] : Infinite (Kt F) :=
  Infinite.of_injective (ground F) (ground F).injective

theorem marginal_zero [Infinite F] [NeZero m] (x : Hom (Kt F)ˣ 1) :
    fwd 1 ((tandem F m).comp (MonoidHom.inl _ _)) x = 0 := by
  have : Infinite (Kt F) := infinite_t
  have hm := NeZero.pos m
  apply stable_inj (by decide : 0 < 1) (show 1 < m+m by omega)
  rw [map_zero]
  change induced _ _ = _
  rw [TwoTerm.induced_one,marginal_symbol,map_zero]

theorem tandem_primitive [Infinite F] [NeZero m] (x : Prim (Single F m) d) :
    fwd (d+1) (tandem F m)
      (cross (show 1+d=d+1 by omega) (loop (time F)) x.val) ∈ Prim _ _ :=
  primitive_cross _ _ ⟨loop (time F), prim_first _⟩ x (marginal_zero _)

#print axioms inverse_first
#print axioms tandem_only
#print axioms marginal_symbol
#print axioms infinite_t
#print axioms marginal_zero
#print axioms tandem_primitive

end WeightProof.Pole
