import AnchorTransport

/-! Projecting to a subgroup detects boundaries modulo its translation relations. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Shear

open WeightProof.Modular WeightProof.Anchor

variable {G H : Type} [Group G] [Group H] {d : ℕ} {K : Subgroup H} {x : Chain H}

theorem normal_difference (K : Subgroup H) (z : Chain K) :
    push K.subtype (N z) - push K.subtype z ∈ rel (K : Set H) := by
  rw [expand z]
  simp only [map_sum,map_smul,← Finset.sum_sub_distrib,← smul_sub]
  refine (rel _).sum_mem fun s _ => (rel _).smul_mem _ ?_
  have h : N (one s) = shift s.head⁻¹ (one s) := by
    rw [N_one,shift,send_one]
    rfl
  rw [h,push_shift]
  exact difference (show (s.head⁻¹).val ∈ (K : Set H) from (s.head⁻¹).property) _

theorem send_rel {V : Type} [Group V] {U : Subgroup V} (f : Chain H →ₗ[ℚ] Chain V)
    (h : ∀ a ∈ K, ∃ b ∈ U, ∀ y, f (shift a y) = shift b (f y)) (hx : x ∈ rel (K : Set H)) :
    f x ∈ rel (U : Set V) := by
  suffices hh : rel (K : Set H) ≤ (rel (U : Set V)).comap f from hh hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,ha,y,rfl⟩
  obtain ⟨b,hb,he⟩ := h a ha
  change f (shift a y - y) ∈ rel (U : Set V)
  rw [map_sub,he]
  exact difference hb _

theorem projected_cycle (hx : x ∈ Degree H d) (hr : raw x ∈ rel (K : Set H))
    (r : H → K) (he : ∀ h : H, ∀ g : K, r (h*g.val) = r h*g) :
    N (send r x) ∈ Cycle K d := by
  refine ⟨N_graded (send_degree _ hx),?_⟩
  change bd (N (send r x)) = 0
  rw [bd_N,bd_eq,raw_send]
  refine annihilate (N.comp (send r)) ?_ hr
  intro a ha y
  have hf : r ∘ (· * a) = (· * (⟨a,ha⟩ : K)) ∘ r := funext (fun x => he _ ⟨a,ha⟩)
  simp only [LinearMap.comp_apply,shift,send_send,hf]
  rw [← send_send,N_send]

theorem projected_fill (hx : x ∈ Degree H d) (hr : raw x ∈ rel (K : Set H))
    (r : H → K) (he : ∀ h : H, ∀ g : K, r (h*g.val) = r h*g)
    (hb : N (send r x) ∈ Boundary K d) :
    ∃ y ∈ Degree H (d+1), x - raw y ∈ rel (K : Set H) := by
  obtain ⟨t,ht,et⟩ := hb
  let f : H → H := K.subtype ∘ r
  have proj : prism f id (raw x) ∈ rel (K : Set H) := by
    refine send_rel _ ?_ hr
    intro a ha
    refine ⟨a,ha,fun y => ?_⟩
    have hh (x) : f (x * a) = f x * a := congrArg Subtype.val (he x ⟨a,ha⟩)
    exact prism_natural f id (· * a) (· * a) hh (fun _ => rfl) y
  have hw := (rel (K : Set H)).sub_mem (normal_difference K (raw t))
    (normal_difference K (send r x))
  rw [← bd_eq,et,sub_sub_sub_cancel_left] at hw
  refine ⟨prism f id x + push K.subtype t,
    (Degree _ _).add_mem (prism_mem _ _ hx) (send_degree _ (graded_le ht)),?_⟩
  rw [map_add,prism_boundary,send_id,raw_push]
  have hv : send f x = push K.subtype (send r x) := by
    unfold f
    rw [← send_send]
    rfl
  rw [hv,show x - (x - push K.subtype (send r x) - prism f id (raw x) +
      push K.subtype (raw t)) =
      (push K.subtype (send r x) - push K.subtype (raw t)) + prism f id (raw x) by abel]
  exact (rel _).add_mem hw proj

#print axioms normal_difference
#print axioms send_rel
#print axioms projected_cycle
#print axioms projected_fill

end WeightProof.Shear
