import PlaneConclusion

/-!
The rank-three fourth homology is spanned by the point stabilizer and the image of identity minus contragredience.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Plane

open WeightProof.Frame WeightProof.Rays WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 3} {d q : ℕ}

open WeightProof.Grid

theorem duality_dual [Infinite F] (ℓ : Hom (Single F 3) 4 →ₗ[ℚ] ℚ)
    (hi : ∀ y, ℓ (fwd 4 (pointGroup F).subtype y) = 0)
    (ht : ∀ y, ℓ (fwd 4 (dual F) y) = ℓ y) (x : Hom (Single F 3) 4) : ℓ x = 0 := by
  obtain ⟨f,hf,_,he⟩ := lift_functional (pointGroup F) ℓ hi
  let a := f + f.comp (push (dual F))
  have hg : Global a := by
    intro u z
    simp only [a,LinearMap.add_apply,LinearMap.comp_apply,push_shift,hf u z,hf (dual F u)]
  have hs : ∀ z, a (push (dual F) z) = a z := by
    intro z
    simp only [a,LinearMap.add_apply,LinearMap.comp_apply,push_push,dual_dual,push_id,add_comm]
  have hval (z : Cycle (Single F 3) 4) : a z.val = ℓ (cl 4 z) + ℓ (cl 4 z) := by
    change f z.val + f (pushCycle 4 (dual F) z).val = _
    rw [he,he,← fwd_cl,ht]
  have hk : Kills (pointGroup F) 4 a := by
    intro y hy hr
    obtain ⟨z,hz,hb,_⟩ := from_subgroup hy hr
    let u : Cycle (pointGroup F) 4 := ⟨z,hz⟩
    let b : Cycle (Single F 3) 4 := ⟨N y - push (pointGroup F).subtype z,boundary_le hb⟩
    have hh := hval b
    rw [(cl_zero _ _).mpr hb,map_zero,add_zero] at hh
    change a (N y - (pushCycle 4 (pointGroup F).subtype u).val) = 0 at hh
    rwa [map_sub,global_N hg,hval,← fwd_cl,hi,add_zero,sub_zero] at hh
  obtain ⟨z,rfl⟩ := cl_surj 4 x
  have hh := duality_detection hg hs hk z
  rw [hval] at hh
  linarith

theorem duality_span [Infinite F] (x : Hom (Single F 3) 4) :
    ∃ (y : Hom (pointGroup F) 4) (z : Hom (Single F 3) 4),
      x = fwd 4 (pointGroup F).subtype y + (z - fwd 4 (dual F) z) := by
  let T := fwd 4 (pointGroup F).subtype
  let R := LinearMap.id - fwd 4 (dual F)
  let W := LinearMap.range T ⊔ LinearMap.range R
  have hx : x ∈ W := by
    by_contra ht
    obtain ⟨ℓ,hℓ,he⟩ := LinearMap.exists_extend_of_notMem (K := ℚ) 0 ht (1:ℚ)
    have h0 (a) (ha : a ∈ W) : ℓ a = 0 := LinearMap.congr_fun hℓ ⟨a,ha⟩
    have hi (y) : ℓ (T y) = 0 := h0 _ (Submodule.mem_sup_left ⟨y,rfl⟩)
    have hr (z) : ℓ (fwd 4 (dual F) z) = ℓ z := by
      have hh := h0 (R z) (Submodule.mem_sup_right ⟨z,rfl⟩)
      change ℓ (z - fwd 4 (dual F) z) = 0 at hh
      rw [map_sub,sub_eq_zero] at hh
      exact hh.symm
    exact zero_ne_one ((duality_dual ℓ hi hr x).symm.trans he)
  obtain ⟨_,⟨y,rfl⟩,_,⟨z,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
  exact ⟨y,z,he.symm⟩

#print axioms duality_dual
#print axioms duality_span

end WeightProof.Plane
