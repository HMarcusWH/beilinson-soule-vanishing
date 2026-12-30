module

public import BeilinsonSoule.SkewFlows

/-!
Gluing with a common finite symmetry group. Average one linear choice of
lifts on the full boundary space. The corrected pieces are cycles fixed
by the respective stabilizers.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Overlap

open Finset

variable {V Y : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup Y] [Module ℚ Y]

theorem section_on_range (f : V →ₗ[ℚ] Y) :
    ∃ s : Y →ₗ[ℚ] V, ∀ v, f (s (f v)) = f v := by
  let r : V →ₗ[ℚ] LinearMap.range f := f.codRestrict _ (fun v => ⟨v,rfl⟩)
  have ht : LinearMap.range r = ⊤ := by
    refine eq_top_iff.mpr (fun x _ => ?_)
    obtain ⟨v,e⟩ := x.property
    exact ⟨v,Subtype.ext e⟩
  obtain ⟨t,et⟩ := LinearMap.exists_rightInverse_of_surjective r ht
  obtain ⟨s,es⟩ := LinearMap.exists_extend t
  refine ⟨s,fun v => ?_⟩
  have a : s (f v) = t (r v) := LinearMap.congr_fun es (r v)
  have b : r (t (r v)) = r v := LinearMap.congr_fun et (r v)
  rw [a]
  exact congrArg Subtype.val b

variable {G : Type*} [Group G] [Fintype G]
  [DistribMulAction G V] [DistribMulAction G Y]
  [SMulCommClass G ℚ V] [SMulCommClass G ℚ Y]

theorem invariant_section (f : V →ₗ[ℚ] Y) (hf : ∀ (g : G) v, f (g • v) = g • f v) :
    ∃ a : Y →ₗ[ℚ] V, (∀ v, f (a (f v)) = f v) ∧
      ∀ (g : G) y, a (g • y) = g • a y := by
  obtain ⟨s,hs⟩ := section_on_range f
  let b : Y →ₗ[ℚ] V :=
    { toFun := fun y => ∑ g : G, g • s (g⁻¹ • y)
      map_add' := by
        intro x y
        simp only [smul_add,map_add,sum_add_distrib]
      map_smul' := by
        intro t y
        simp only [smul_comm (_ : G) t,map_smul,RingHom.id_apply,smul_sum] }
  have card : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have eb (y : Y) : b y = ∑ g : G, g • s (g⁻¹ • y) := rfl
  refine ⟨(Fintype.card G : ℚ)⁻¹ • b,?_,?_⟩
  · intro v
    have e (g : G) : f (g • s (g⁻¹ • f v)) = f v := by
      rw [hf,← hf g⁻¹ v,hs,hf,smul_inv_smul]
    rw [LinearMap.smul_apply,eb,map_smul,map_sum]
    simp only [e,sum_const,card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ card]
  · intro h y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,eb,eb,smul_comm h]
    congr 1
    rw [smul_sum,
      ← Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => g • s (g⁻¹ • h • y))]
    simp only [Equiv.coe_mulLeft,mul_inv_rev,← smul_smul,inv_smul_smul]

theorem average {ι : Type*} [Fintype ι] (f : V →ₗ[ℚ] Y)
    (hf : ∀ (g : G) v, f (g • v) = g • f v)
    (H : ι → Set G) (boundaries : Sub V)
    (local_exact : ∀ i v, f v = 0 → (∀ g ∈ H i, g • v = v) → v ∈ boundaries)
    (z : ι → V) (fixed : ∀ i, ∀ g ∈ H i, g • z i = z i)
    (closed : ∑ i, f (z i) = 0) : ∑ i, z i ∈ boundaries := by
  obtain ⟨s,hs,e⟩ := invariant_section f hf
  have k (i : ι) : z i - s (f (z i)) ∈ boundaries := by
    refine local_exact i _ (by rw [map_sub,hs,sub_self]) ?_
    intro g hg
    rw [smul_sub,← e,← hf,fixed i g hg]
  have b := boundaries.sum_mem (t := univ) (f := fun i => z i - s (f (z i))) (fun i _ => k i)
  rwa [sum_sub_distrib,← map_sum,closed,map_zero,sub_zero] at b

end BeilinsonSoule.Overlap
