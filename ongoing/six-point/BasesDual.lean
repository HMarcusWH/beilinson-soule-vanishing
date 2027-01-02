import BasesPairing

/-!
Exactness and realization for additive cocycles of signed configurations.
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


open Stable WeightProof.Integral

theorem one_realize (l : K F (d+1) →ₗ[ℚ] ℚ) :
    ∃ f : Z F 1 (d+1), δ _ f.val = 0 ∧
      ∀ x, number (includePrim F (d+1) x) f = l x := by
  obtain ⟨g,hg⟩ := realize_reduced (by omega) (l.comp (Polar.project F (d+1)))
  have hc : up F _ g.val = 0 := g.property.2
  obtain ⟨b,hb,he⟩ := strict_form g.property.1 (by rw [hc,map_zero])
  let y := route (liftStretch F 1 (d+1)) 1 (d+1) g
  have ht : route (stretch _) 1 (d+1) g.val = y.val :=
    route_map (Z F 1 (d+1)).subtype (fun _ => rfl) _ _ g
  rw [ht] at he
  let v : Z F 1 (d+1) := ⟨up F _ b,up_preserve b hb,up_up b⟩
  refine ⟨y-v,he,fun x => ?_⟩
  rw [map_sub,stable_cob _ v b rfl,sub_zero]
  have hu := hg (includePrim F _ x)
  rw [LinearMap.comp_apply,project_primitive (by omega)] at hu
  exact (route_fixed_dual x g).trans hu

theorem one_reflect {f : Z F 1 (d+1)} (ha : δ _ f.val = 0)
    (hz : ∀ x, number (includePrim F (d+1) x) f = 0) :
    ∃ b ∈ Ribbon.Row _ 1, δ _ b = 0 ∧ up F d b = f.val := by
  have h (n : ℕ) (x : Slat.Cycle (Equipment F n 1) (d+1)) :
      lin (value (bundle F n 1) f.val) x.val = 0 := by
    have hu := project_number (by omega) ha (put n (fwd _ (tube F n) (cl _ x)))
    rw [hz,number,sample_tube,against_cl] at hu
    exact hu.symm
  obtain ⟨z,hz',he⟩ := row_solve 1 f.property.1 h
  obtain ⟨b,hb,hb',hv⟩ := rises (basis_mixed F) (by decide : 0 < 1) d z hz'
    (show δ _ (up F d z) = 0 by rw [he,ha])
  change up F d b = up F d (route (stretch _) 1 d z) at hv
  rw [← route_map _ up_equiv,he,route_fixed (additive_square f.property.1 ha) (by decide)] at hv
  exact ⟨b,hb,hb',hv⟩

#print axioms one_realize
#print axioms one_reflect

end WeightProof.Bases
