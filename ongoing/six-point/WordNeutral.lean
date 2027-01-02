import WordBridge

/-!
On an omitted face, a common invariant subspace with identical action
there and on its quotient suffices for equality of all traces.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I J V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def Neutral (L : Submodule k V) (a b : V ≃ₗ[k] V) : Prop :=
  (∀ x ∈ L, a x ∈ L) ∧ (∀ x ∈ L, a.symm x ∈ L) ∧
  (∀ x ∈ L, b x = a x) ∧ ∀ x, b x - a x ∈ L

variable {L : Submodule k V} {a b c d : V ≃ₗ[k] V}

theorem neutral_refl (L : Submodule k V) :
    Neutral L (LinearEquiv.refl k V) (LinearEquiv.refl k V) := by
  exact ⟨fun _ h => h,fun _ h => h,fun _ _ => rfl,by simp⟩

theorem neutral_trans (h : Neutral L a b) (g : Neutral L c d) :
    Neutral L (a.trans c) (b.trans d) := by
  obtain ⟨ha,ha',hb,hb'⟩ := h
  obtain ⟨hc,hc',hd,hd'⟩ := g
  refine ⟨fun x hx => hc _ (ha _ hx),fun x hx => ha' _ (hc' _ hx),
    fun x hx => ?_,fun x => ?_⟩
  · simp [hb x hx,hd _ (ha x hx)]
  · have hh := L.add_mem (hd' (b x)) (hc _ (hb' x))
    rwa [map_sub,sub_add_sub_cancel] at hh

theorem neutral_symm (h : Neutral L a b) : Neutral L a.symm b.symm := by
  obtain ⟨ha,ha',hb,hb'⟩ := h
  refine ⟨ha',ha,fun x hx => ?_, fun x => ?_⟩
  · apply b.injective
    rw [b.apply_symm_apply,hb _ (ha' x hx),a.apply_symm_apply]
  · have hh := L.neg_mem (ha' _ (hb' (b.symm x)))
    rwa [b.apply_symm_apply,map_sub,a.symm_apply_apply,neg_sub] at hh

theorem neutral_trace [FiniteDimensional k V] (h : Neutral L a b) :
    LinearMap.trace k V b.toLinearMap = LinearMap.trace k V a.toLinearMap := by
  obtain ⟨_,_,hb,hb'⟩ := h
  let d := (b.toLinearMap - a.toLinearMap).codRestrict L hb'
  have ee : d.comp L.subtype = 0 := by
    ext x
    change b (x : V) - a (x : V) = 0
    exact sub_eq_zero.mpr (hb _ x.property)
  rw [← sub_eq_zero,← map_sub]
  change LinearMap.trace k V (L.subtype.comp d) = 0
  rw [LinearMap.trace_comp_comm',ee,map_zero]

theorem neutral_loop {A B : I → V ≃ₗ[k] V} {i : I} (h : ∀ j, j ≠ i → Neutral L (A j) (B j))
    {w : Path I} (hw : avoid i w) :
    Neutral L (travel A w) (travel B w) := by
  induction w with
  | nil => exact neutral_refl L
  | cons x w ih =>
    obtain ⟨⟨ha,hb⟩,ht⟩ := (avoid_cons ..).mp hw
    exact neutral_trans (ih ht) (neutral_trans (h _ ha) (neutral_symm (h _ hb)))

#print axioms neutral_refl
#print axioms neutral_trans
#print axioms neutral_symm
#print axioms neutral_trace
#print axioms neutral_loop

end WeightProof.Recognizable
