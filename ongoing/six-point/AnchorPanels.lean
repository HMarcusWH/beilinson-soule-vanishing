import AnchorCore
import AnchorDifference

/-!
For each term with two possible outside vertices, keep the complementary
block twice, once in each outside coordinate system. These are the only
possible vertex sets in the differential of the lifted chain.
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

def baseSet (U : Subgroup H) (d : ℕ) (s : Slat H) :=
  entries s \ outside U d s

def views (U : Subgroup H) (d : ℕ) (s : Slat H) :=
  (outside U d s).image fun o => (baseSet U d s).image (· * o⁻¹)

def pairs (U : Subgroup H) (d : ℕ) (x : Chain H) :=
  x.support.filter fun s => 2 ≤ (outside U d s).card

def panels (U : Subgroup H) (d : ℕ) (x : Chain H) :=
  (pairs U d x).biUnion (views U d)

theorem pairs_sub (hd : 3 ≤ d) {x : Chain H} (hx : x ∈ Degree H (d+1)) :
    pairs U d x ⊆ x.support.filter (Layer U d) := by
  intro s hs
  obtain ⟨hs,h⟩ := Finset.mem_filter.mp hs
  have hl : s.len = d+1 := (Finsupp.mem_supported _ _).mp hx hs
  exact Finset.mem_filter.mpr ⟨hs,(outside_count hd hl).2 h⟩

theorem panel_count (U : Subgroup H) (hd : 3 ≤ d) {x : Chain H}
    (hx : x ∈ Degree H (d+1)) :
    (panels U d x).card ≤ 2 * (x.support.filter (Layer U d)).card := by
  refine Finset.card_biUnion_le.trans ?_
  have h (s) (hs : s ∈ pairs U d x) : (views U d s).card ≤ 2 := by
    have hl : s.len = d+1 := (Finsupp.mem_supported _ _).mp hx (Finset.mem_filter.mp hs).1
    exact Finset.card_image_le.trans (outside_count hd hl).1
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Finset.card_le_card (pairs_sub hd hx))

theorem panel_size {x : Chain H} (hx : x ∈ Degree H (d+1)) {E : Finset H}
    (h : E ∈ panels U d x) : E.card ≤ d := by
  obtain ⟨s,hs,hh⟩ := Finset.mem_biUnion.mp h
  obtain ⟨hs,hc⟩ := Finset.mem_filter.mp hs
  have hl : s.len = d+1 := (Finsupp.mem_supported _ _).mp hx hs
  obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp hh
  refine Finset.card_image_le.trans ?_
  have sub : outside U d s ⊆ entries s := Finset.filter_subset _ _
  rw [baseSet,Finset.card_sdiff_of_subset sub]
  have := entries_le s
  omega

private theorem contained (hd : 3 ≤ d) (hs : s.len = d+1) {E : Finset H}
    (hE : E ⊆ entries s) (hk : d ≤ E.card) (he : Block U E) :
    E ⊆ baseSet U d s := by
  intro o ho
  refine Finset.mem_sdiff.mpr ⟨hE ho,fun h => ?_⟩
  obtain ⟨_,F,hF,hf,hb,hn⟩ := Finset.mem_filter.mp h
  have hdis : Disjoint E F := Finset.disjoint_left.mpr fun x hx hx' => hn x hx' (he x hx _ ho)
  have hc := (Finset.card_le_card (Finset.union_subset hE hF)).trans (entries_le s)
  rw [Finset.card_union_of_disjoint hdis] at hc
  omega

theorem inside_base (hd : 3 ≤ d) (hs : s.len = d+1) (ht : s.Touches t) :
    Within (baseSet U d s) (flow U d (one t)) := by
  have hl : t.len = d := Nat.succ.inj (ht.len.symm.trans hs)
  intro v hv
  change v ∈ (alternate (d-1) (edge U (one t))).support at hv
  by_cases hn : Inside U t
  · simp [edge_inside hn] at hv
  rw [edge_outside hn] at hv
  obtain ⟨r,hr,hr'⟩ := from_map _ hv
  change r ∈ ((raw (one t)).filter (Inside U)).support at hr
  rw [Finsupp.support_filter] at hr
  obtain ⟨hr,he⟩ := Finset.mem_filter.mp hr
  have hm : one t ∈ Degree H d := Finsupp.single_mem_supported _ _ hl
  have hl' : r.len = d-1 := (Finsupp.mem_supported _ _).mp (raw_degree hm) hr
  have hk : d ≤ (entries r).card := by
    by_contra! h
    rw [alternate_kill hl' (by omega)] at hr'
    simp at hr'
  have sub := (subset_touch (incident hr)).trans (subset_touch ht)
  have hmr : one r ∈ Degree H (d-1) := Finsupp.single_mem_supported _ _ hl'
  exact alternate_within hmr (within_one (contained hd hs sub hk he)) _ hr'

theorem view_of_face (hd : 3 ≤ d) (hs : s.len = d+1) (ht : s.Touches t)
    {v : Slat H} (hv : v ∈ (liftFace U d (one t)).support) :
    ∃ E ∈ views U d s, entries v ⊆ E := by
  have hl : t.len = d := Nat.succ.inj (ht.len.symm.trans hs)
  rw [lift_one] at hv
  obtain ⟨r,hr,hr'⟩ := from_map _ hv
  have hn : flow U d (one t) ≠ 0 := fun h => by simp [h] at hr
  have ho := outside_mono (subset_touch ht) le_rfl (point_mem (active hl hn))
  refine ⟨_,Finset.mem_image_of_mem _ ho,?_⟩
  rw [shift,send_one] at hr'
  rw [from_one hr',entries_map]
  exact Finset.image_mono _ (inside_base hd hs ht _ hr)

def defect (U : Subgroup H) (d : ℕ) : Chain H →ₗ[ℚ] Chain H :=
  raw.comp (liftFace U (d+1)) + (liftFace U d).comp raw

theorem defect_support (hd : 3 ≤ d) (hs : s.len = d+1)
    (ht : t ∈ (defect U d (one s)).support) :
    2 ≤ (outside U d s).card ∧ ∃ E ∈ views U d s, entries t ⊆ E := by
  rw [defect,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply] at ht
  have hc : 2 ≤ (outside U d s).card := by
    by_contra! h
    have ha : Aligned U d 1 s := by
      refine ⟨(point U d s)⁻¹,fun o ho => .inl ?_⟩
      rw [Finset.card_le_one.mp (show (outside U d s).card ≤ 1 by omega)
        _ ho _ (point_mem ⟨o,ho⟩)]
    obtain ⟨w,_,he,_⟩ := single_difference hd hs ha
    rw [← he,shift_one,sub_self] at ht
    simp at ht
  have hz : flow U (d+1) (one s) = 0 := by
    by_contra h
    have := outside_unique hd hs (active hs h)
    omega
  rw [lift_one,hz,map_zero,map_zero,zero_add] at ht
  obtain ⟨r,hr,hr'⟩ := from_map _ ht
  exact ⟨hc,view_of_face hd hs (incident hr) hr'⟩

theorem cover_lift (hd : 3 ≤ d) {x : Chain H} (hx : x ∈ Degree H (d+1))
    (hb : liftFace U d (bd x) = 0) :
    Cover (panels U d x) (raw (liftFace U (d+1) x)) := by
  rw [bd_eq,lift_N] at hb
  intro t ht
  have hh : t ∈ (defect U d x).support := by
    rwa [defect,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,hb,add_zero]
  obtain ⟨s,hs,hh'⟩ := from_map _ hh
  have hl : s.len = d+1 := (Finsupp.mem_supported _ _).mp hx hs
  obtain ⟨hc,E,hE,he⟩ := defect_support hd hl hh'
  exact ⟨E,Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,hc⟩,hE⟩,he⟩

#print axioms pairs_sub
#print axioms panel_count
#print axioms panel_size
#print axioms inside_base
#print axioms view_of_face
#print axioms defect_support
#print axioms cover_lift

end WeightProof.Anchor
