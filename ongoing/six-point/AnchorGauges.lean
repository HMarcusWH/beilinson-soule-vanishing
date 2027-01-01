import AnchorCharts

/-!
Right translations may be chosen separately on the cosets U v.
The transition on a second-layer simplex is a single group element.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

open WeightProof.Modular

variable {G H : Type} [Group G] [Group H] {d : ℕ} {U K : Subgroup H} {x : Chain H}

variable {F : Type} [Group F] {K' : Subgroup F} {f : H → F}

def Gauge (U : Subgroup H) (c : H → F) : Prop :=
  ∀ a b, a*b⁻¹ ∈ U → c a = c b

def coordinates (ρ : H →* F) (c : H → F) (v : H) := ρ v * c v

def link (ρ : H →* F) (c : H → F) (v a b : H) :=
  (c (v*a⁻¹))⁻¹ * ρ (a*b⁻¹) * c (v*b⁻¹)

theorem pure_lift (U : Subgroup H) (hx : x ∈ Degree H d) {s : Slat H}
    (hs : s ∈ (liftFace U d x).support) : Inside U s := by
  obtain ⟨t,ht,ht'⟩ := from_map _ hs
  rw [lift_one] at ht'
  obtain ⟨r,hr,hr'⟩ := from_map _ ht'
  rw [shift,send_one] at hr'
  have e : s = r.tag (point U d t)⁻¹ := from_one hr'
  rw [e,inside_tag]
  change r ∈ (alternate (d-1) (edge U (one t))).support at hr
  by_cases hn : Inside U t
  · simp [edge_inside hn] at hr
  rw [edge_outside hn] at hr
  obtain ⟨v,hv,hv'⟩ := from_map _ hr
  change v ∈ ((raw (one t)).filter (Inside U)).support at hv
  rw [Finsupp.support_filter] at hv
  obtain ⟨hv,he⟩ := Finset.mem_filter.mp hv
  have hl : t.len = d := (Finsupp.mem_supported _ _).mp hx ht
  have hm : one t ∈ Degree H d := Finsupp.single_mem_supported _ _ hl
  have hl' : v.len = d-1 := (Finsupp.mem_supported _ _).mp (raw_degree hm) hv
  have hm' : one v ∈ Degree H (d-1) := Finsupp.single_mem_supported _ _ hl'
  have sub := alternate_within hm' (within_one (Finset.Subset.refl _)) _ hv'
  exact fun _ ha _ hb => he _ (sub ha) _ (sub hb)

theorem gauge_compatible {c : H → F} (ρ : H →* F) (hc : Gauge U c) (hx : x ∈ Degree H d) :
    Compatible ρ (coordinates ρ c) (liftFace U d x) := by
  intro s hs
  have h := pure_lift U hx hs
  have hh : (entries s).Nonempty := by
    cases s with
    | tip a => exact ⟨a,Finset.mem_singleton_self _⟩
    | add a t => exact ⟨a,Finset.mem_insert_self _ _⟩
  obtain ⟨a,ha⟩ := hh
  exact ⟨c a,fun v hv => congrArg (ρ v * ·) (hc _ _ (h _ hv _ ha))⟩

theorem base_block (hd : 3 ≤ d) {s : Slat H} (hs : s.len = d+1)
    (ht : 2 ≤ (outside U d s).card) :
    Block U (baseSet U d s) ∧ (baseSet U d s).Nonempty := by
  obtain ⟨_,⟨E,hE,hk,he⟩,_⟩ := (outside_count hd hs).2 ht
  have sub : E ⊆ baseSet U d s := by
    intro o ho
    refine Finset.mem_sdiff.mpr ⟨hE ho,fun h => ?_⟩
    obtain ⟨_,D,hD,hk',_,hn⟩ := Finset.mem_filter.mp h
    have hdis : Disjoint E D := Finset.disjoint_left.mpr fun x hx hx' => hn x hx' (he x hx _ ho)
    have hh := (Finset.card_le_card (Finset.union_subset hE hD)).trans (entries_le s)
    rw [Finset.card_union_of_disjoint hdis] at hh
    omega
  have eq : E = baseSet U d s := by
    refine Finset.eq_of_subset_of_card_le sub ?_
    have hsub : outside U d s ⊆ entries s := Finset.filter_subset _ _
    rw [baseSet,Finset.card_sdiff_of_subset hsub]
    have := entries_le s
    omega
  rw [← eq]
  exact ⟨he,Finset.card_pos.mp (by omega)⟩

theorem link_eq {c : H → F} {a b v w : H} (ρ : H →* F) (hc : Gauge U c)
    (h : v*w⁻¹ ∈ U) : link ρ c v a b = link ρ c w a b := by
  have he (t : H) : c (v*t⁻¹) = c (w*t⁻¹) := hc _ _ (by simpa [mul_inv_rev,← mul_assoc] using h)
  rw [link,link,he a,he b]

def Covers (K' : Subgroup F) (ρ : H →* F) (c : H → F) (U : Subgroup H) (d : ℕ) (x : Chain H) :=
  ∀ s ∈ pairs U d x, ∀ a ∈ outside U d s, ∀ b ∈ outside U d s,
    ∀ v ∈ baseSet U d s, link ρ c v a b ∈ K'

theorem gauge_matches (hd : 3 ≤ d) {ρ : H →* F} {c : H → F} (hc : Gauge U c)
    (hx : x ∈ Degree H (d+1)) (h : Covers K' ρ c U d x) :
    Matches K' (coordinates ρ c) U d x := by
  intro s hs a ha b hb
  by_cases he : a = b
  · exact ⟨1,K'.one_mem,fun v _ => by rw [he,mul_one]⟩
  have ht : 2 ≤ (outside U d s).card := Finset.one_lt_card.mpr ⟨a,ha,b,hb,he⟩
  obtain ⟨hf,v,hv⟩ := base_block hd ((Finsupp.mem_supported _ _).mp hx hs) ht
  refine ⟨_,h _ (Finset.mem_filter.mpr ⟨hs,ht⟩) a ha b hb v hv,fun w hw => ?_⟩
  rw [link_eq (a := a) (b := b) ρ hc (hf v hv w hw)]
  simp [coordinates,link,← mul_assoc]

theorem gauge_descent (hd : 3 ≤ d) {ρ : H →* F} {c : H → F} {t : Chain H}
    (hx : x ∈ Degree H (d+1)) (ht : t ∈ Cycle H d)
    (h0 : liftFace U d (bd x) = 0)
    (hb : N (alternate d (select U (bd x))) = N (alternate d t))
    (hc : Gauge U c) (h : Covers K' ρ c U d x) :
    ComesFrom K' d (push ρ t) (x.support.card * flowCost (d+1)) :=
  descend hd hx ht h0 hb (gauge_compatible ρ hc hx) (gauge_matches hd hc hx h)

#print axioms pure_lift
#print axioms gauge_compatible
#print axioms base_block
#print axioms link_eq
#print axioms gauge_matches
#print axioms gauge_descent

end WeightProof.Anchor
