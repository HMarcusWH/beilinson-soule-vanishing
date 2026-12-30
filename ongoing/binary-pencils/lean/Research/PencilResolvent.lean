module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace BeilinsonSoule.Pencils

open Module LinearMap Submodule

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {ι : Type*} (H : V →ₗ[F] V) (x : V)
variable {a : ι → F} {w : ι → V}

theorem resolvents_independent (ha : Function.Injective a)
    (hw : ∀ i, H (w i)=x+a i • w i) (hx : x ∉ Submodule.span F (Set.range w)) :
    LinearIndependent F w := by
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hx
  let T : V →ₗ[F] V := H - ((f x)⁻¹ • f.comp H).smulRight x
  apply Module.End.eigenvectors_linearIndependent' T a ha
  intro i
  constructor
  · have hf₀ : f (w i)=0 :=
      LinearMap.mem_ker.mp (hker (subset_span (Set.mem_range_self i)))
    rw [Module.End.mem_eigenspace_iff]
    simp only [T, LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, hw, map_add, map_smul, hf₀, mul_zero,add_zero,smul_eq_mul,
      inv_mul_cancel₀ hf,one_smul,add_sub_cancel_left]
  · intro he
    have H₀ := hw i
    rw [he,map_zero,smul_zero,add_zero] at H₀
    exact hx (H₀ ▸ Submodule.zero_mem _)

theorem resolvent_span_invariant (hw : ∀ i, H (w i)=x+a i • w i)
    (hx : x ∈ Submodule.span F (Set.range w)) :
    ∀ z ∈ Submodule.span F (Set.range w), H z ∈ Submodule.span F (Set.range w) := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    rw [hw]
    exact Submodule.add_mem _ hx
      (Submodule.smul_mem _ _ (subset_span (Set.mem_range_self _)))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add z t _ _ hz ht => rw [map_add]; exact Submodule.add_mem _ hz ht
  | smul k z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz

theorem resolvent_span [Fintype ι] (J : Submodule F V) [FiniteDimensional F J]
    (ha : Function.Injective a) (hw : ∀ i, H (w i)=x+a i • w i)
    (hj : ∀ i, w i ∈ J) (hsize : finrank F J < Fintype.card ι) :
    x ∈ Submodule.span F (Set.range w) := by
  by_contra hn
  have H₀ := resolvents_independent H x ha hw hn
  have H₁ : LinearIndependent F (fun i => (⟨w i,hj i⟩ : J)) :=
    LinearIndependent.of_comp J.subtype H₀
  exact (not_le_of_gt hsize) H₁.fintype_card_le_finrank

end BeilinsonSoule.Pencils
