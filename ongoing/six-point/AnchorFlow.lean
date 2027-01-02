import AnchorSets
import Progression

/-!
Project onto the simplices in a right coset. The difference between
projecting before and after the raw differential anticommutes with that
differential. Its alternating part is concentrated on a unique outside
vertex, which supplies a canonical translation of the surviving face.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

variable {H : Type} [Group H] {d : ℕ} {U : Subgroup H} {s t : Slat H}

def select (U : Subgroup H) : Chain H →ₗ[ℚ] Chain H where
  toFun x := x.filter (Inside U)
  map_add' _ _ := Finsupp.filter_add ..
  map_smul' _ _ := Finsupp.filter_smul ..

theorem select_one (U : Subgroup H) (s : Slat H) :
    select U (one s) = if Inside U s then one s else 0 := by
  change (one s).filter _ = _
  split
  · rename_i h
    exact Finsupp.filter_single_of_pos _ h
  · rename_i h
    exact Finsupp.filter_single_of_neg _ h

theorem select_degree (U : Subgroup H) {x : Chain H} (hx : x ∈ Degree H d) :
    select U x ∈ Degree H d ∧ (select U x).support.card ≤ x.support.card := by
  have hsub : (select U x).support ⊆ x.support := Finset.filter_subset _ _
  exact ⟨(Finsupp.mem_supported _ _).mpr (fun _ hs =>
    (Finsupp.mem_supported _ _).mp hx (hsub hs)), Finset.card_le_card hsub⟩

theorem select_shift (U : Subgroup H) (g : H) (x : Chain H) :
    select U (shift g x) = shift g (select U x) := by
  rw [expand x]
  simp only [map_sum, map_smul, shift, send_one, show Slat.map (· * g) = tag g from rfl,
    select_one, inside_tag, apply_ite, map_zero]

theorem select_N (U : Subgroup H) (x : Chain H) : select U (N x) = N (select U x) := by
  rw [expand x]
  simp only [map_sum, map_smul, N_one, select_one, core, inside_tag, apply_ite, map_zero]

def edge (U : Subgroup H) : Chain H →ₗ[ℚ] Chain H :=
  (select U).comp raw - raw.comp (select U)

def flow (U : Subgroup H) (k : ℕ) : Chain H →ₗ[ℚ] Chain H :=
  (alternate (k-1)).comp (edge U)

theorem flow_shift (U : Subgroup H) (d : ℕ) (g : H) (x : Chain H) :
    flow U d (shift g x) = shift g (flow U d x) := by
  have hr (y : Chain H) : raw (shift g y) = shift g (raw y) := raw_send _ _
  have he : edge U (shift g x) = shift g (edge U x) := by
    simp only [edge, LinearMap.sub_apply, LinearMap.comp_apply, hr, select_shift, map_sub]
  rw [flow, LinearMap.comp_apply, he]
  exact alternate_send _ (fun _ _ h => mul_right_cancel h) _ _

theorem flow_raw (U : Subgroup H) (d : ℕ) (x : Chain H) :
    raw (flow U (d+1) x) = -flow U d (raw x) := by
  have he : raw (edge U x) = -edge U (raw x) := by
    simp only [edge, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, raw_raw,
      map_zero, sub_zero, zero_sub, neg_neg]
  simp only [flow, LinearMap.comp_apply, alternate_raw, he, map_neg, Nat.add_sub_cancel]

omit [Group H] in
theorem incident {t : Slat H} (h : t ∈ (raw (one s)).support) : s.Touches t := by
  rw [raw_one, Finsupp.mem_support_iff, ofIntegral_apply, Int.cast_ne_zero] at h
  exact touches_bord h

theorem edge_inside (hs : Inside U s) : edge U (one s) = 0 := by
  rw [edge, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, select_one,
    ite_eq_left hs, sub_eq_zero]
  apply (Finsupp.filter_eq_self_iff _ _).mpr
  intro t ht
  have sub := subset_touch (incident (Finsupp.mem_support_iff.mpr ht))
  exact fun _ hx _ hy => hs _ (sub hx) _ (sub hy)

theorem edge_outside (hs : ¬ Inside U s) : edge U (one s) = select U (raw (one s)) := by
  simp only [edge, LinearMap.sub_apply, LinearMap.comp_apply, select_one, ite_eq_right hs,
    map_zero, sub_zero]

def flowCost (d : ℕ) := (d+1) * altCost (d-1)

theorem flow_single (U : Subgroup H) (hs : s.len = d) :
    flow U d (one s) ∈ Degree H (d-1) ∧ (flow U d (one s)).support.card ≤ flowCost d := by
  change alternate (d-1) (edge U (one s)) ∈ _ ∧
    (alternate (d-1) (edge U (one s))).support.card ≤ _
  by_cases h : Inside U s
  · rw [edge_inside h, map_zero]
    exact ⟨(Degree H _).zero_mem, by simp⟩
  have hm : one s ∈ Degree H d := Finsupp.single_mem_supported _ _ hs
  obtain ⟨hp,cp⟩ := select_degree U (raw_degree hm)
  rw [edge_outside h]
  obtain ⟨hf,cf⟩ := alternate_degree hp
  have hb : (raw (one s)).support.card ≤ d+1 :=
    (raw_bound hm).trans ((Nat.mul_le_mul_right _ (one_bound s)).trans (Nat.one_mul _).le)
  exact ⟨hf, cf.trans (Nat.mul_le_mul_right _ (cp.trans hb))⟩

private theorem exterior_point {E : Finset H}
    (he : Block U E) (hn : ¬ Inside U s) :
    ∃ o ∈ entries s, ∀ x ∈ E, x * o⁻¹ ∉ U := by
  by_contra! h
  apply hn
  intro a ha b hb
  obtain ⟨x,hx,hxa⟩ := h a ha
  obtain ⟨y,hy,hyb⟩ := h b hb
  have hh := U.mul_mem (U.mul_mem (U.inv_mem hxa) (he x hx y hy)) hyb
  simpa [mul_inv_rev, mul_assoc] using hh

theorem active (hs : s.len = d) (h : flow U d (one s) ≠ 0) :
    (outside U d s).Nonempty := by
  by_cases hn : Inside U s
  · simp [flow,edge_inside hn] at h
  change alternate (d-1) (edge U (one s)) ≠ 0 at h
  rw [edge_outside hn] at h
  have hm : one s ∈ Degree H d := Finsupp.single_mem_supported _ _ hs
  by_contra hh
  apply h
  rw [expand (select U _), map_sum]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hi : t ∈ ((raw (one s)).filter (Inside U)).support := ht
  rw [Finsupp.support_filter] at hi
  obtain ⟨ht',he⟩ := Finset.mem_filter.mp hi
  have hl : t.len = d-1 := (Finsupp.mem_supported _ _).mp (raw_degree hm) ht'
  have sub := subset_touch (incident ht')
  obtain ⟨o,ho,ho'⟩ := exterior_point (E := entries t) he hn
  have hc : (entries t).card ≤ d-1 := by
    by_contra! h'
    exact hh ⟨o,Finset.mem_filter.mpr ⟨ho,entries t,sub,by omega,he,ho'⟩⟩
  rw [map_smul,alternate_kill hl hc,smul_zero]

/-- Lift the alternating face by translating its omitted vertex to the identity. -/
def liftFace (U : Subgroup H) (k : ℕ) : Chain H →ₗ[ℚ] Chain H :=
  Finsupp.linearCombination ℚ (fun t => shift (point U k t)⁻¹ (flow U k (one t)))

theorem lift_one (U : Subgroup H) (k : ℕ) (s : Slat H) :
    liftFace U k (one s) = shift (point U k s)⁻¹ (flow U k (one s)) := by
  rw [liftFace,one,Finsupp.linearCombination_single,one_smul]
  rfl

theorem lift_tag (U : Subgroup H) (k : ℕ) (s : Slat H) (g : H) :
    liftFace U k (one (s.tag g)) = liftFace U k (one s) := by
  have he : one (s.tag g) = shift g (one s) := (send_one _ s).symm
  rw [lift_one, lift_one, point_tag, he, flow_shift, ← shift_mul]
  simp [mul_inv_rev, ← mul_assoc]

theorem lift_N (U : Subgroup H) (k : ℕ) (x : Chain H) :
    liftFace U k (N x) = liftFace U k x := by
  rw [expand x]
  simp only [map_sum,map_smul,N_one,core,lift_tag]

theorem N_lift (U : Subgroup H) (k : ℕ) (x : Chain H) :
    N (liftFace U k x) = N (flow U k x) := by
  rw [expand x]
  simp only [map_sum,map_smul,lift_one,shift,N_send]

theorem lift_bound (U : Subgroup H) {x : Chain H} (hx : x ∈ Degree H d) :
    liftFace U d x ∈ Degree H (d-1) ∧
    (liftFace U d x).support.card ≤ x.support.card * flowCost d := by
  have he : liftFace U d x =
      ∑ s ∈ x.support, x s • shift (point U d s)⁻¹ (flow U d (one s)) := by
    exact (congrArg (liftFace U d) (expand x)).trans (by simp only [map_sum,map_smul,lift_one])
  rw [he]
  have h (s) (hs : s ∈ x.support) := flow_single U
    (show s.len = d from (Finsupp.mem_supported _ _).mp hx hs)
  exact ⟨(Degree H _).sum_mem fun s hs =>
    (Degree H _).smul_mem _ (send_degree _ (h s hs).1),
    sum_bound _ _ _ fun s hs => (Finset.card_le_card Finsupp.support_smul).trans
      ((map_bound _ _).trans (h s hs).2)⟩

#print axioms select_one
#print axioms select_degree
#print axioms select_shift
#print axioms select_N
#print axioms flow_shift
#print axioms flow_raw
#print axioms incident
#print axioms edge_inside
#print axioms edge_outside
#print axioms flow_single
#print axioms active
#print axioms lift_one
#print axioms lift_tag
#print axioms lift_N
#print axioms N_lift
#print axioms lift_bound

end WeightProof.Anchor
