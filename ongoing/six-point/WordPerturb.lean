import WordNeutral

/-!
Invertible lifts of changes on a subrepresentation. The correction factors
through the smaller space. The same formula works on rectangular blocks.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I J V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable {s t : V →ₗ[k] W} {a b : V ≃ₗ[k] V} {f : W ≃ₗ[k] W} {d : W →ₗ[k] V}

def changed (t : V →ₗ[k] W) (f : W ≃ₗ[k] W) (d : W →ₗ[k] V) : W →ₗ[k] W :=
  f.toLinearMap + t.comp d

theorem changed_action (h : ∀ x, f (s x) = t (a x))
    (g : ∀ x, d (s x) = b x - a x) (x : V) :
    changed t f d (s x) = t (b x) := by
  change f (s x) + t (d (s x)) = _
  rw [h,g,map_sub]
  abel

def correction (s : V →ₗ[k] W) (b : V ≃ₗ[k] V)
    (f : W ≃ₗ[k] W) (d : W →ₗ[k] V) : W →ₗ[k] W :=
  f.symm.toLinearMap - s.comp (b.symm.toLinearMap.comp (d.comp f.symm.toLinearMap))

def perturb (h : ∀ x, f (s x) = t (a x))
    (g : ∀ x, d (s x) = b x - a x) : W ≃ₗ[k] W :=
  { changed t f d with
    invFun := correction s b f d
    left_inv := by
      intro w
      have hh : f.symm (changed t f d w) = w + s (a.symm (d w)) := by
        apply f.injective
        rw [f.apply_symm_apply,map_add,h,a.apply_symm_apply]
        rfl
      change f.symm (changed t f d w) - s (b.symm (d (f.symm (changed t f d w)))) = _
      rw [hh,map_add d,g,a.apply_symm_apply,add_sub_cancel, b.symm_apply_apply,add_sub_cancel_right]
    right_inv := by
      intro w
      change changed t f d (f.symm w - s (b.symm (d (f.symm w)))) = _
      rw [map_sub,changed_action h g,b.apply_symm_apply]
      change f (f.symm w) + t (d (f.symm w)) - _ = _
      rw [f.apply_symm_apply,add_sub_cancel_right] }

theorem bridge_perturb (h : ∀ x, f (s x) = t (a x))
    (g : ∀ x, d (s x) = b x - a x) :
    Bridge s t a b f (perturb h g) := by
  refine ⟨h,changed_action h g,d,g,fun w => ?_⟩
  change t (d w) = f w + t (d w) - f w
  abel

theorem neutral_perturb (h : ∀ x, f (s x) = t (a x)) (g : ∀ x, d (s x) = b x - a x)
    {L : Submodule k W} (hf : ∀ x ∈ L, f x ∈ L) (hi : ∀ x ∈ L, f.symm x ∈ L)
    (hz : ∀ x ∈ L, d x = 0) (hm : ∀ x, t (d x) ∈ L) :
    Neutral L f (perturb h g) := by
  refine ⟨hf,hi,fun w hw => ?_,fun w => ?_⟩
  · change f w + t (d w) = f w
    simp [hz w hw]
  · change f w + t (d w) - f w ∈ L
    rw [add_sub_cancel_left]
    exact hm w

#print axioms changed_action
#print axioms bridge_perturb
#print axioms neutral_perturb

end WeightProof.Recognizable
