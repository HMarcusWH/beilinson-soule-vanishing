import CofactorCost
import HornFrontier

/-!
The entries of a representation span a finite space over the constants exactly when it preserves a full finite model.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Coefficients

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


open PolyRep WeightProof.Constants
open scoped Pointwise

variable [Algebra k F] {f : G →* Single F n} {g : G →* Single F m}


def Limited (k : Type) [Field k] [Algebra k F] (f : G →* Single F n) : Prop :=
  ∃ A : Submodule k F, A.FG ∧ ∀ t i j, (f t).val i j ∈ A

theorem finite_sub {A B : Submodule k V} (h : A ≤ B) (hf : B.FG) : A.FG := by
  let : FiniteDimensional k B := (Submodule.fg_iff_finiteDimensional B).mp hf
  exact (Submodule.fg_iff_finiteDimensional A).mpr
    (FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h))

theorem of_model (h : Cofactor.Model k f) : Limited k f := by
  obtain ⟨L,hL,hj,hs⟩ := h
  let A (i : Fin n) : Submodule k F := L.map (LinearMap.proj i)
  refine ⟨⨆ i, A i,Submodule.fg_iSup A (fun i => hL.map _),fun t i j => ?_⟩
  apply le_iSup A i
  have he := hs t _ (hj j)
  rw [mulVec_single_one] at he
  exact ⟨_,he,rfl⟩

theorem to_model (h : Limited k f) : Cofactor.Model k f := by
  obtain ⟨A,hA,hf⟩ := h
  let L : Submodule k (Vec F n) := Submodule.span k
    (Set.range fun p : G × Fin n => (f p.1).val *ᵥ Pi.single p.2 1)
  have he : L ≤ Submodule.pi Set.univ (fun _ => A) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨t,j⟩,rfl⟩ i _
    change ((f t).val *ᵥ Pi.single j 1) i ∈ A
    rw [mulVec_single_one]
    exact hf t i j
  refine ⟨L,finite_sub he (Submodule.fg_pi fun _ => hA),fun j => ?_,fun t v hv => ?_⟩
  · apply Submodule.subset_span
    exact ⟨(1,j),by simp only [map_one,Units.val_one,one_mulVec]⟩
  unfold L at hv
  induction hv using Submodule.span_induction with
  | zero => rw [Matrix.mulVec_zero]; exact L.zero_mem
  | add v w _ _ e g => rw [Matrix.mulVec_add]; exact L.add_mem e g
  | smul a v _ e => rw [Matrix.mulVec_smul]; exact L.smul_mem a e
  | mem v hv =>
    obtain ⟨⟨s,j⟩,rfl⟩ := hv
    apply Submodule.subset_span
    exact ⟨(t*s,j),by simp only [map_mul,Units.val_mul,mulVec_mulVec]⟩

theorem model_iff : Cofactor.Model k f ↔ Limited k f := ⟨of_model,to_model⟩

#print axioms finite_sub
#print axioms of_model
#print axioms to_model
#print axioms model_iff

end WeightProof.Coefficients
