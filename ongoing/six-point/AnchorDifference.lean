import AnchorFlow

/-!
For each term s in a witness, the possible omitted vertices in the
relevant faces belong to outside U d s. If after independent changes
of origin each such set sits in a single step with the same multiplier,
the differential of the entire lifted chain is a single difference.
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

/-- The order matters: a right translation by g follows the first shift u. -/
def Aligned (U : Subgroup H) (d : ℕ) (g : H) (s : Slat H) : Prop :=
  ∃ u : H, ∀ o ∈ outside U d s, o⁻¹ = u ∨ o⁻¹ = u * g

def AlignedOn (U : Subgroup H) (d : ℕ) (x : Chain H) : Prop :=
  ∃ g : H, ∀ s ∈ x.support, Aligned U d g s

private theorem aligned_small (g : H) (hc : (outside U d s).card ≤ 1) :
    Aligned U d g s := by
  refine ⟨(point U d s)⁻¹, fun o ho => .inl ?_⟩
  rw [Finset.card_le_one.mp hc o ho _ (point_mem ⟨o,ho⟩)]

theorem aligned_of_few (hd : 3 ≤ d) {x : Chain H} (hx : x ∈ Degree H (d+1))
    (hf : (x.support.filter (Layer U d)).card ≤ 1) : AlignedOn U d x := by
  have hc (t) (ht : t ∈ x.support) := outside_count (U := U) hd
    (show t.len = d+1 from (Finsupp.mem_supported _ _).mp hx ht)
  by_cases he : ∃ t ∈ x.support, 2 ≤ (outside U d t).card
  · obtain ⟨t,ht,ht'⟩ := he
    obtain ⟨a,b,_,hab⟩ := Finset.card_eq_two.mp (le_antisymm (hc t ht).1 ht')
    refine ⟨a * b⁻¹, fun s hs => ?_⟩
    by_cases sm : (outside U d s).card ≤ 1
    · exact aligned_small _ sm
    have eq := Finset.card_le_one.mp hf _ (Finset.mem_filter.mpr ⟨hs,(hc s hs).2 (by omega)⟩)
      _ (Finset.mem_filter.mpr ⟨ht,(hc t ht).2 ht'⟩)
    subst s
    refine ⟨a⁻¹,fun o ho => ?_⟩
    rw [hab,Finset.mem_insert,Finset.mem_singleton] at ho
    rcases ho with rfl | rfl
    · exact .inl rfl
    · exact .inr (inv_mul_cancel_left _ _).symm
  push Not at he
  exact ⟨1,fun t ht => aligned_small _ (Nat.le_of_lt_succ (he t ht))⟩

private theorem base (hd : 3 ≤ d) (hs : s.len = d+1) {g : H} (h : Aligned U d g s) :
    ∃ u : H, (∀ o ∈ outside U d s, o⁻¹ = u ∨ o⁻¹ = u*g) ∧
      raw (liftFace U (d+1) (one s)) = -shift u (flow U d (raw (one s))) := by
  by_cases he : flow U (d+1) (one s) = 0
  · obtain ⟨u,hu⟩ := h
    have h' := (flow_raw U d (one s)).symm
    rw [he,map_zero,neg_eq_zero] at h'
    exact ⟨u,hu,by rw [lift_one,he,h',map_zero,map_zero,map_zero,neg_zero]⟩
  have hm := active hs he
  have hc := outside_unique hd hs hm
  have ho : point U (d+1) s ∈ outside U d s :=
    outside_mono (Finset.Subset.refl _) (by omega) (point_mem hm)
  refine ⟨(point U (d+1) s)⁻¹,fun o h' => Or.inl ?_, ?_⟩
  · rw [Finset.card_le_one.mp hc _ h' _ ho]
  rw [lift_one,shift,raw_send,flow_raw,map_neg]

def errorCost (d : ℕ) := (d+2) * flowCost d

theorem single_difference (hd : 3 ≤ d) (hs : s.len = d+1) {g : H}
    (h : Aligned U d g s) :
    ∃ w ∈ Degree H (d-1), shift g w - w =
      raw (liftFace U (d+1) (one s)) + liftFace U d (raw (one s)) ∧
      w.support.card ≤ errorCost d := by
  obtain ⟨u,hu,eu⟩ := base hd hs h
  let x := raw (one s)
  have ho : one s ∈ Degree H (d+1) := Finsupp.single_mem_supported _ _ hs
  have hx : x ∈ Degree H d := raw_degree ho
  have size : x.support.card ≤ d+2 := (raw_bound ho).trans
    ((Nat.mul_le_mul_right _ (one_bound _)).trans (Nat.one_mul _).le)
  let W (t : Slat H) : Chain H :=
    if (point U d t)⁻¹ = u then 0 else shift u (flow U d (one t))
  have hl (t) (ht : t ∈ x.support) : t.len = d := (Finsupp.mem_supported _ _).mp hx ht
  have local_step (t) (ht : t ∈ x.support) :
      shift g (W t) - W t = -shift u (flow U d (one t)) + liftFace U d (one t) := by
    rw [lift_one]
    by_cases h0 : flow U d (one t) = 0
    · simp [W,h0]
    have ht' := outside_mono (subset_touch (incident ht)) le_rfl (point_mem (active (hl t ht) h0))
    by_cases he : (point U d t)⁻¹ = u
    · simp [W,he]
    rw [show W t = shift u (flow U d (one t)) from ite_eq_right he, ← shift_mul,
      (hu _ ht').resolve_left he]
    abel
  have sizeW (t) (ht : t ∈ x.support) :
      W t ∈ Degree H (d-1) ∧ (W t).support.card ≤ flowCost d := by
    obtain ⟨ht',hc⟩ := flow_single U (hl t ht)
    unfold W
    split
    · exact ⟨(Degree H _).zero_mem,by simp⟩
    · exact ⟨send_degree _ ht', (map_bound _ _).trans hc⟩
  refine ⟨∑ t ∈ x.support, x t • W t, (Degree H _).sum_mem fun t ht =>
    (Degree H _).smul_mem _ (sizeW t ht).1, ?_, ?_⟩
  · rw [eu]
    change _ = -shift u (flow U d x) + liftFace U d x
    conv_rhs => rw [expand x]
    simp only [map_sum,map_smul,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← smul_sub,local_step t ht,smul_add,smul_neg]
  refine (sum_bound _ _ (flowCost d) fun t ht =>
    (Finset.card_le_card Finsupp.support_smul).trans (sizeW t ht).2).trans ?_
  exact Nat.mul_le_mul_right _ size

/-- The extra term on the right allows arbitrary inputs. It vanishes when
each term of the witnessed boundary is pure or has no large pure face. -/
theorem sum_difference (hd : 3 ≤ d) {x : Chain H} (hx : x ∈ Degree H (d+1))
    (h : AlignedOn U d x) :
    ∃ (g : H) (w : Chain H), w ∈ Degree H (d-1) ∧ shift g w - w =
      raw (liftFace U (d+1) x) + liftFace U d (bd x) ∧
      w.support.card ≤ x.support.card * errorCost d := by
  obtain ⟨g,hg⟩ := h
  have st (s) (hs : s ∈ x.support) := single_difference hd
    (show s.len = d+1 from (Finsupp.mem_supported _ _).mp hx hs) (hg s hs)
  choose! w hw he hc using st
  refine ⟨g, ∑ s ∈ x.support, x s • w s, (Degree H _).sum_mem fun s hs =>
    (Degree H _).smul_mem _ (hw s hs), ?_, sum_bound _ _ _ fun s hs =>
      (Finset.card_le_card Finsupp.support_smul).trans (hc s hs)⟩
  rw [bd_eq,lift_N]
  conv_rhs => rw [expand x]
  simp only [map_sum,map_smul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s hs => by rw [← smul_sub,he s hs,smul_add]

/-- Support of the filling produced by applying the cyclic contraction
to the lift. Here m is the support of the witness. -/
def contractionCost (d m : ℕ) :=
  max (m * flowCost (d+1) + 2 * (m * errorCost d))
    ((m * flowCost (d+1)) * ((m * errorCost d) * d))

theorem contract (hd : 3 ≤ d) {x : Chain H} (hx : x ∈ Degree H (d+1))
    (h : AlignedOn U d x) (hb : liftFace U d (bd x) = 0) :
    ∃ v ∈ Graded H (d+1), bd v = N (flow U (d+1) x) ∧
      v.support.card ≤ contractionCost d x.support.card := by
  obtain ⟨g,w,hw,he,hc⟩ := sum_difference hd hx h
  rw [hb,add_zero] at he
  obtain ⟨hy,cy⟩ := lift_bound U hx
  obtain ⟨v,hv,ev,cv⟩ := Progression.fill_difference (d := d) (by omega) hy hw g he
  rw [N_lift] at ev
  exact ⟨v,hv,ev,cv.trans (max_le_max
    (Nat.add_le_add cy (Nat.mul_le_mul_left _ hc)) (Nat.mul_le_mul cy (Nat.mul_le_mul_right _ hc)))⟩

#print axioms aligned_of_few
#print axioms single_difference
#print axioms sum_difference
#print axioms contract

end WeightProof.Anchor
