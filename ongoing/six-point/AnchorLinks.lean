import AnchorTransport
import AnchorPanels

/-!
Choose labels on the vertices of the lifted faces. For every second-layer
term its two views of the base must differ by one right translation in
the transport group. The resulting raw differential is a sum of relations
for that group. The labels can be chosen independently of the coefficients.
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

def Matched (K' : Subgroup F) (f : H → F) (U : Subgroup H) (d : ℕ) (s : Slat H) :=
  ∀ a ∈ outside U d s, ∀ b ∈ outside U d s, ∃ g ∈ K',
    ∀ v ∈ baseSet U d s, f (v*a⁻¹)*g = f (v*b⁻¹)

def Matches (K' : Subgroup F) (f : H → F) (U : Subgroup H) (d : ℕ) (x : Chain H) :=
  ∀ s ∈ x.support, Matched K' f U d s

omit [Group H] [Group F] in
theorem map_ext {s : Slat H} {f g : H → F} (h : ∀ v ∈ entries s, f v = g v) :
    s.map f = s.map g := by
  induction s with
  | tip a => rw [map,map,h a (Finset.mem_singleton_self _)]
  | add a t ih =>
    rw [map,map,h a (Finset.mem_insert_self _ _),ih (fun u hu => h _ (Finset.mem_insert_of_mem hu))]

omit [Group H] [Group F] in
theorem send_ext {f g : H → F} {S : Finset H} (hw : Within S x)
    (h : ∀ v ∈ S, f v = g v) : send f x = send g x := by
  rw [expand x]
  simp only [map_sum,map_smul,send_one]
  exact Finset.sum_congr rfl fun s hs => by rw [map_ext (s := s) (fun v hv => h v (hw _ hs hv))]

private theorem label_pivot {s : Slat H} (hs : s.len = d+1) (U : Subgroup H) :
    ∃ a : H, ((outside U d s).Nonempty → a ∈ outside U d s) ∧
      raw (liftFace U (d+1) (one s)) = -shift a⁻¹ (flow U d (raw (one s))) := by
  by_cases h0 : flow U (d+1) (one s) = 0
  · have h' := (flow_raw U d (one s)).symm
    rw [h0,map_zero,neg_eq_zero] at h'
    exact ⟨_,point_mem,by rw [lift_one,h0,h',map_zero,map_zero,map_zero,neg_zero]⟩
  have hh := active hs h0
  exact ⟨point U (d+1) s,fun _ => outside_mono (Finset.Subset.refl _) (by omega) (point_mem hh),
    by rw [lift_one,shift,raw_send,flow_raw,map_neg]⟩

private theorem matched_term (hd : 3 ≤ d) {s : Slat H} (hs : s.len = d+1)
    (hm : Matched K' f U d s) : send f (defect U d (one s)) ∈ rel (K' : Set F) := by
  obtain ⟨a,ha,eh⟩ := label_pivot hs U
  rw [defect,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,eh,neg_add_eq_sub]
  rw [expand (raw (one s))]
  simp only [map_sum,map_smul,← Finset.sum_sub_distrib,← smul_sub]
  refine (rel _).sum_mem fun t ht => ?_
  refine (rel _).smul_mem _ ?_
  rw [map_sub,lift_one]
  by_cases h0 : flow U d (one t) = 0
  · simp [h0]
  have hi := incident ht
  have hl : t.len = d := Nat.succ.inj (hi.len.symm.trans hs)
  have ho := outside_mono (subset_touch hi) le_rfl (point_mem (active hl h0))
  obtain ⟨g,hg,hf⟩ := hm _ (ha ⟨_,ho⟩) _ ho
  have e : shift g (send f (shift a⁻¹ (flow U d (one t)))) =
      send f (shift (point U d t)⁻¹ (flow U d (one t))) := by
    simp only [shift,send_send]
    exact send_ext (inside_base hd hs hi) hf
  rw [← e]
  exact difference hg _

theorem relative_boundary (hd : 3 ≤ d) (hx : x ∈ Degree H (d+1)) (hb : liftFace U d (bd x) = 0)
    (h : Matches K' f U d x) :
    raw (send f (liftFace U (d+1) x)) ∈ rel (K' : Set F) := by
  rw [bd_eq,lift_N] at hb
  have e : raw (liftFace U (d+1) x) = defect U d x := by
    rw [defect,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,hb,add_zero]
  rw [raw_send,e,expand x]
  simp only [map_sum,map_smul]
  exact (rel _).sum_mem fun s hs => (rel _).smul_mem _
    (matched_term hd ((Finsupp.mem_supported _ _).mp hx hs) (h s hs))

#print axioms map_ext
#print axioms send_ext
#print axioms relative_boundary

end WeightProof.Anchor
