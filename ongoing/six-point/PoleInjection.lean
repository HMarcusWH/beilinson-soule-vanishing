import PoleProduct

/-!
Multiplication by the parameter injects stable primitive classes and raises their Adams weight by one.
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


theorem parameter_weight [Infinite F] :
    Integral.psi (Kt F) 1 (parameter F) = (2:ℚ)^1 • parameter F := by
  have : Infinite (Kt F) := infinite_t
  let W := LinearMap.ker (Integral.psi (Kt F) 1 - (2:ℚ)^1 • LinearMap.id)
  have he : band (Integral.psi (Kt F) 1) 1 1 ≤ W := by
    refine band_le ?_
    intro i hi hj x hx
    obtain rfl : i=1 := by omega
    exact sub_eq_zero.mpr hx
  exact sub_eq_zero.mp (he (absolute_band (by decide : 0 < 1) (parameter F)))

theorem suspend_weight [Infinite F] (hd : 0 < d) {x : K F d}
    (hx : Integral.psi F d x = (2:ℚ)^q • x) :
    Integral.psi (Kt F) (d+1) (suspend F hd x) = (2:ℚ)^(q+1) • suspend F hd x := by
  rw [Nat.add_comm q 1,suspend,LinearMap.comp_apply]
  exact product_eigen (show 1+d=d+1 by omega) (by decide) hd (parameter_weight (F := F)) (Change.on_eigen (ground F) q x hx)

theorem suspend_injective [Infinite F] (hd : 0 < d) :
    Function.Injective (suspend F hd) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨m,hm,x,rfl⟩ := Stable.cover (d+2) z
  have : NeZero m := ⟨by omega⟩
  have : Infinite (Kt F) := infinite_t
  have he := suspend_ordinary hd x
  rw [hz,map_zero] at he
  have hh := stable_inj (F := Kt F) (d := d+1) (by omega) (show d+1 < m+m by omega)
    (he.symm.trans (map_zero _).symm)
  apply prim_injective
  rw [map_zero,prim_apply]
  exact tandem_reflect hd _ hh

theorem lower_degree [Infinite F] (hd : 0 < d) (h : Vanishes (Kt F) (q+1) (d+1)) :
    Vanishes F q d := by
  apply le_antisymm _ bot_le
  intro x hx
  have he : Integral.psi F d x = (2:ℚ)^q • x := sub_eq_zero.mp hx
  exact (Submodule.mem_bot ℚ).mpr
    (suspend_injective hd ((vanish_on h (suspend_weight hd he)).trans (map_zero _).symm))

#print axioms parameter_weight
#print axioms suspend_weight
#print axioms suspend_injective
#print axioms lower_degree

end WeightProof.Pole
