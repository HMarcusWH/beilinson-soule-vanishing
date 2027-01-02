import WordCone

/-!
A perturbation through two smaller vector spaces. A compatible change of an
arrow lifts to an invertible arrow, with the same change of trace on all
closed paths. No injectivity of the comparison maps is needed here.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I J V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def Bridge (s t : V →ₗ[k] W) (a b : V ≃ₗ[k] V) (f g : W ≃ₗ[k] W) : Prop :=
  (∀ x, f (s x) = t (a x)) ∧ (∀ x, g (s x) = t (b x)) ∧
  ∃ d : W →ₗ[k] V, (∀ x, d (s x) = b x - a x) ∧ (∀ w, t (d w) = g w - f w)

variable {s t u : V →ₗ[k] W} {a b c e : V ≃ₗ[k] V} {f g r z : W ≃ₗ[k] W}

theorem bridge_refl (s : V →ₗ[k] W) :
    Bridge s s (LinearEquiv.refl k V) (LinearEquiv.refl k V)
      (LinearEquiv.refl k W) (LinearEquiv.refl k W) :=
  ⟨fun _ => rfl, fun _ => rfl, 0, by simp, by simp⟩

theorem bridge_trans (h : Bridge s t a b f g) (j : Bridge t u c e r z) :
    Bridge s u (a.trans c) (b.trans e) (f.trans r) (g.trans z) := by
  obtain ⟨ha,hb,d,hd,hd'⟩ := h
  obtain ⟨hc,he,l,hl,hl'⟩ := j
  refine ⟨fun x => by simp [ha,hc],fun x => by simp [hb,he],
    (e.toLinearMap.comp d) + (l.comp f.toLinearMap), ?_, ?_⟩
  · intro x
    change e (d (s x)) + l (f (s x)) = e (b x) - c (a x)
    rw [hd,map_sub,ha,hl]
    abel
  · intro w
    change u (e (d w) + l (f w)) = z (g w) - r (f w)
    rw [map_add,← he,hl',hd',map_sub]
    abel

theorem bridge_symm (h : Bridge s t a b f g) : Bridge t s a.symm b.symm f.symm g.symm := by
  obtain ⟨ha,hb,d,hd,hd'⟩ := h
  have inv : ∀ x, f.symm (t x) = s (a.symm x) := fun x => by
    apply f.injective
    simp [ha]
  have inv' : ∀ x, g.symm (t x) = s (b.symm x) := fun x => by
    apply g.injective
    simp [hb]
  refine ⟨inv, inv', -(b.symm.toLinearMap.comp (d.comp f.symm.toLinearMap)), ?_, ?_⟩
  · intro x
    change -(b.symm (d (f.symm (t x)))) = _
    rw [inv, hd, map_sub, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, neg_sub]
  · intro w
    change s (-(b.symm (d (f.symm w)))) = _
    rw [map_neg,← inv',hd',map_sub,LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply,neg_sub]

theorem bridge_trace [FiniteDimensional k V] [FiniteDimensional k W]
    (h : Bridge s s a b f g) :
    LinearMap.trace k W g.toLinearMap - LinearMap.trace k W f.toLinearMap =
      LinearMap.trace k V b.toLinearMap - LinearMap.trace k V a.toLinearMap := by
  obtain ⟨_,_,d,hd,hd'⟩ := h
  have hx : b.toLinearMap - a.toLinearMap = d.comp s := LinearMap.ext fun x => (hd x).symm
  have hy : g.toLinearMap - f.toLinearMap = s.comp d := LinearMap.ext fun w => (hd' w).symm
  rw [← map_sub,← map_sub,hx,hy]
  exact LinearMap.trace_comp_comm' d s

theorem bridge_loop {A B : I → V ≃ₗ[k] V} {F G : I → W ≃ₗ[k] W}
    (h : ∀ i, Bridge s t (A i) (B i) (F i) (G i)) (w : Path I) :
    Bridge s s (travel A w) (travel B w) (travel F w) (travel G w) := by
  induction w with
  | nil => exact bridge_refl s
  | cons a w ih => exact bridge_trans ih (bridge_trans (h a.1) (bridge_symm (h a.2)))

#print axioms bridge_refl
#print axioms bridge_trans
#print axioms bridge_symm
#print axioms bridge_trace
#print axioms bridge_loop

end WeightProof.Recognizable
