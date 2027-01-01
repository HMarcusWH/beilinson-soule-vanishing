import PoleBound

/-!
The subgroup with image in a fixed subspace under each difference from the identity.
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
open Matrix WeightProof.Integral WeightProof.Polar

variable {m : ℕ}


variable {G B : Type} [Group G] [AddCommGroup B] [Module F B] {k d : ℕ}

open WeightProof.OneCycle

def within (u : G →* (Module.End F B)ˣ) (V : Submodule F B) : Subgroup G where
  carrier := {g | ((u g).val-1).range ≤ V}
  one_mem' := by
    change ((u 1).val-1).range ≤ _
    rw [map_one,Units.val_one,sub_self,LinearMap.range_zero]
    exact bot_le
  mul_mem' := by
    intro g h hg hh
    change ((u (g*h)).val-1).range ≤ _
    rw [map_mul,Units.val_mul,show (u g).val*(u h).val - 1 =
      ((u g).val-1)*(u h).val + ((u h).val-1) by
        rw [sub_mul,one_mul,← add_sub_assoc,sub_add_cancel]]
    exact (LinearMap.range_add_le _ _).trans
      (sup_le ((LinearMap.range_comp_le_range _ _).trans hg) hh)
  inv_mem' := by
    intro g hg
    change ((u g⁻¹).val-1).range ≤ _
    rw [map_inv]
    change ((u g).inv-1).range ≤ _
    rw [show (u g).inv-1 = -(((u g).val-1)*(u g).inv) by
        rw [sub_mul,one_mul,(u g).val_inv,neg_sub],LinearMap.range_neg]
    exact (LinearMap.range_comp_le_range _ _).trans hg

theorem within_val {u : G →* (Module.End F B)ˣ} {V : Submodule F B}
    (g : within u V) {x : B} (hx : x ∈ V) : (u g.val).val x ∈ V := by
  have hh : ((u g.val).val-1).range ≤ V := g.prop
  have hk : (u g.val).val x - x ∈ V := hh ⟨x,rfl⟩
  simpa only [sub_add_cancel] using V.add_mem hk hx

theorem enter_back {A : Type} [AddCommGroup A] [Module F A] (s : Port F A B)
    {x : B} (hx : x ∈ s.enter.range) : s.enter (s.leave x) = x := by
  obtain ⟨b,rfl⟩ := hx
  rw [s.back]

def narrow (u : G →* (Module.End F B)ˣ) (s : Port F (Fin m → F) B) :
    within u s.enter.range →* (Module.End F (Fin m → F))ˣ :=
  MonoidHom.toHomUnits ({
    toFun := fun g => s.leave.comp ((u g.val).val.comp s.enter)
    map_one' := by
      apply LinearMap.ext
      intro x
      simp only [OneMemClass.coe_one,map_one,Units.val_one,LinearMap.comp_apply,
        Module.End.one_apply,s.back]
    map_mul' := by
      intro g h
      apply LinearMap.ext
      intro x
      simp only [Subgroup.coe_mul,map_mul,Units.val_mul,LinearMap.comp_apply,Module.End.mul_apply]
      rw [enter_back s (within_val h (LinearMap.mem_range_self _ x))]
    } : within u s.enter.range →* Module.End F (Fin m → F))

def shorten (u : G →* (Module.End F B)ˣ) (s : Port F (Fin m → F) B) :
    within u s.enter.range →* Single F m :=
  (Units.map Matrix.toLinAlgEquiv'.symm.toMonoidHom).comp (narrow u s)

theorem shorten_apply (u : G →* (Module.End F B)ˣ) (s : Port F (Fin m → F) B)
    (g : within u s.enter.range) :
    (convertGL F m (shorten u s g)).val = s.leave.comp ((u g.val).val.comp s.enter) := by
  change Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm (narrow u s g).val) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem convert_inj : Function.Injective (convertGL F m) := by
  intro g h e
  exact Units.ext (Matrix.toLinAlgEquiv'.injective (congrArg Units.val e))

#print axioms within_val
#print axioms enter_back
#print axioms shorten_apply
#print axioms convert_inj

end WeightProof.Pole
