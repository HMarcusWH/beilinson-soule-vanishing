import BasesEvaluate

/-!
Pair the correction polynomials with the additive part of stable homology.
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

def number (x : Space F d) : Z F 1 d →ₗ[ℚ] ℚ := sampler F d x

theorem double_number (x : Space F d) (f : Z F 1 d) :
    number x (liftStretch F 1 d f) = number (double F d x) f :=
  DFunLike.congr_fun (alone_twice (response F 1 d) x) f

theorem stable_cob (x : Space F (d+1)) (f : Z F 1 (d+1))
    (b : Maps (Disc F d)) (he : f.val = up F d b) : number x f = 0 := by
  obtain ⟨n,y,rfl⟩ := full_cover x
  obtain ⟨z,rfl⟩ := cl_surj _ y
  rw [number,sample_gate,against_cl,he]
  exact value_cob _ _ z.property.2

theorem route_fixed_dual (x : K F d) (f : Z F 1 d) :
    number (includePrim F d x) (route (liftStretch F 1 d) 1 d f) =
      number (includePrim F d x) f := by
  let L := number (includePrim F d x)
  let t : ℚ →ₗ[ℚ] ℚ := (2:ℚ) • LinearMap.id
  have he (f) : t (L f) = L (liftStretch F 1 d f) := by
    unfold L
    rw [double_number,double_primitive]
    change (2:ℚ) • _ = sampler F d _ f
    rw [map_smul,LinearMap.smul_apply]; rfl
  exact (route_map L he 1 d f).symm.trans (route_fixed rfl (by decide : 0 < 1) d)

theorem sub_exact (x : Space F (d+1)) {f g : Z F 1 (d+1)} (b : Maps (Disc F d))
    (he : f.val - g.val = up F d b) : number x f = number x g := by
  rw [← sub_eq_zero,← map_sub]
  exact stable_cob x (f-g) b he

theorem project_number (hd : 0 < d) {f : Z F 1 d} (ha : δ _ f.val = 0) (x : Space F d) :
    number (includePrim F d (Polar.project F d x)) f = number x f := by
  let L : Space F d →ₗ[ℚ] ℚ := (sampler F d).flip f
  let t : ℚ →ₗ[ℚ] ℚ := (2:ℚ) • LinearMap.id
  have he (x) : t (L x) = L (double F d x) := by
    change (2:ℚ) • (number x f) = number _ f
    have hh : liftStretch F 1 d f = (2:ℚ) • f :=
      Subtype.ext (additive_square f.property.1 ha)
    rw [← double_number,hh,map_smul]
  rw [project_spec hd]
  exact (isolate_map L he 1 d x).symm.trans
    (isolate_fixed (T := t) (j := 1) (by rw [pow_one]; rfl) d)

#print axioms double_number
#print axioms stable_cob
#print axioms route_fixed_dual
#print axioms sub_exact
#print axioms project_number

end WeightProof.Bases
