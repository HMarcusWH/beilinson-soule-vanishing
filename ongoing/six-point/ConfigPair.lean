import ConfigStable

/-!
All functionals on the quotient by boundaries correspond to closed additive basis cochains.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.ConfigK

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


def traceForm (l : Residue F d →ₗ[ℚ] ℚ) : Z F 1 d :=
  ⟨single (l.comp (output F d).mkQ),single_row _,by
    change up F d (single (l.comp (output F d).mkQ)) = 0
    rw [← dual_down]
    have he : (l.comp (output F d).mkQ).comp (down F d) = 0 := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply,(zero_class _).mpr (show ∃ z, down F d z = down F d x from ⟨x,rfl⟩),
        map_zero,LinearMap.zero_apply]
    rw [he,single_zero]⟩

theorem trace_add (l : Residue F d →ₗ[ℚ] ℚ) : δ _ (traceForm l).val = 0 :=
  single_cob _

theorem trace_number (l : Residue F d →ₗ[ℚ] ℚ) (x : Space F d) :
    number x (traceForm l) = l (realizeSpace F d x) := by
  obtain ⟨n,y,rfl⟩ := full_cover x
  obtain ⟨z,rfl⟩ := cl_surj d y
  rw [number,sample_gate,against_cl,realize_put,encodeHom_cl]
  exact (encode_move _ (l.comp (output F d).mkQ) _).symm

theorem trace_onto (f : Z F 1 d) (h : δ _ f.val = 0) :
    ∃ l : Residue F d →ₗ[ℚ] ℚ, traceForm l = f := by
  have he : (learn h).comp (down F d) = 0 := by
    apply single_inj
    rw [dual_down,single_learn h f.property.1,single_zero]
    exact f.property.2
  have hb : output F d ≤ LinearMap.ker (learn h) := by
    rintro _ ⟨y,rfl⟩
    exact DFunLike.congr_fun he y
  refine ⟨(output F d).liftQ (learn h) hb,Subtype.ext ?_⟩
  exact single_learn h f.property.1

theorem realize_projection (hd : 0 < d) (x : Space F d) :
    realizeSpace F d (includePrim F d (Polar.project F d x)) = realizeSpace F d x := by
  apply by_functionals
  intro l
  rw [← trace_number,← trace_number,project_number hd (trace_add l)]

#print axioms trace_add
#print axioms trace_number
#print axioms trace_onto
#print axioms realize_projection

end WeightProof.ConfigK
