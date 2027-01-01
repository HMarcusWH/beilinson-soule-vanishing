import AnchorRatios

/-!
A cycle represented by a single vertex set after alternation. Average
over the periods of that set. Every boundary term of a nonzero average
must have a translate of different coefficient. Such a translation
cannot be a period. The exceptional-vertex lemma then supplies a small
finite group containing all relevant ratios.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

variable {H : Type} [Group H] {S : Finset H} {d : ℕ} {x : Chain H}

open WeightProof.Modular

def periods (S : Finset H) : Subgroup H where
  carrier := {g | ∀ a ∈ S, a*g ∈ S}
  one_mem' := fun a ha => by rwa [mul_one]
  mul_mem' {g k} hg hk := fun a ha => by rw [← mul_assoc]; exact hk _ (hg a ha)
  inv_mem' {g} hg := by
    have e : S.image (· * g) = S := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro a ha
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
        exact hg x hx
      rw [Finset.card_image_of_injective _ (fun _ _ h => mul_right_cancel h)]
    intro a ha
    rw [← e] at ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    rwa [mul_inv_cancel_right]

theorem finite_periods (hs : S.Nonempty) : Finite (periods S) := by
  obtain ⟨x,hx⟩ := hs
  let f : periods S → ↥S := fun g => ⟨x*g.val,g.prop x hx⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (mul_left_cancel (congrArg (fun r : ↥S => r.val) h)))

theorem different_in_fibre (h : N x = 0) {t : Slat H} (ht : t ∈ x.support) :
    ∃ u ∈ x.support, u.core = t.core ∧ x u ≠ x t := by
  by_contra! h'
  let T := x.support.filter fun u => u.core = t.core
  have hc : 0 < T.card := Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
  have he : N x t.core = ∑ _u ∈ T, x t := by
    conv_lhs => rw [expand x,map_sum,Finsupp.finsetSum_apply]
    unfold T
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [map_smul,N_one,Finsupp.smul_apply,one,Finsupp.single_apply,smul_eq_mul]
    split
    · rename_i e
      rw [mul_one,h' _ hu e]
    rw [mul_zero]
  rw [h,Finsupp.zero_apply,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℚ,smul_eq_mul] at he
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne') (Finsupp.mem_support_iff.mp ht) he.symm

theorem shift_total {U : Subgroup H} [Fintype U] {g : H} (hg : g ∈ U) (x : Chain H) :
    shift g (total U x) = total U x := by
  rw [Modular.total_apply,map_sum]
  simp only [← shift_mul]
  exact Equiv.sum_comp (Equiv.mulRight (⟨g,hg⟩ : U)) fun t => shift t.val x

theorem periods_within [Fintype (periods S)] (h : Within S x) :
    Within S (total (periods S) x) := by
  intro t ht
  rw [Modular.total_apply] at ht
  obtain ⟨g,_,hg⟩ := from_sum ht
  obtain ⟨u,hu,hu'⟩ := from_map _ hg
  rw [shift,send_one] at hu'
  rw [from_one hu',entries_map]
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  exact g.prop b (h _ hu hb)

private theorem partial_shift (hd : 0 < d) (hx : x ∈ Degree H d) (he : alternate d x = x)
    (hne : x ≠ 0) (hn : N (raw x) = 0) (hc : S.card ≤ d+1) (hw : Within S x)
    (hp : ∀ g ∈ periods S, shift g x = x) (v : H) (hv : v ∈ S) :
    ∃ g, Misses S v g := by
  obtain ⟨t,ht,hv'⟩ := must_hit hd hx he hne hw hc hv
  obtain ⟨u,hu,hu',hu''⟩ := different_in_fibre hn ht
  let g := t.head⁻¹ * u.head
  have eq : t.tag g = u := by
    unfold g
    rw [← tag_tag]
    change t.core.tag u.head = u
    rw [← hu',tag_core]
  have ok (a) (ha : a ∈ S) (hne : a ≠ v) : a*g ∈ S := by
    apply within_raw hw _ hu
    rw [← eq,tag,entries_map]
    exact Finset.mem_image_of_mem _ (hv' (Finset.mem_erase.mpr ⟨hne,ha⟩))
  refine ⟨g,fun h => hu'' ?_,ok⟩
  have hg : g ∈ periods S := by
    intro a ha
    by_cases hn : a = v
    · rwa [hn]
    exact ok a ha hn
  have hinj : Function.Injective (tag g) := by
    intro a b e
    simpa only [tag_tag,mul_inv_cancel,tag_one] using congrArg (tag g⁻¹) e
  have e : shift g (raw x) (t.tag g) = raw x t :=
    Finsupp.mapDomain_apply_of_injective hinj _ t
  have hr : shift g (raw x) = raw x := (raw_send _ _).symm.trans (congrArg raw (hp g hg))
  rwa [hr,eq] at e

theorem orbit_fill (hd : 2 ≤ d) (hx : x ∈ Degree H d) (he : alternate d x = x)
    (hn : N (raw x) = 0) (hc : S.card = d+1) (hw : Within S x) :
    ∃ b ∈ Graded H (d+1), bd b = N x ∧ b.support.card ≤ x.support.card * (d+2) := by
  by_cases h0 : N x = 0
  · exact ⟨0,(Graded H _).zero_mem,by rw [h0,map_zero],by simp⟩
  have : Finite (periods S) := finite_periods (Finset.card_pos.mp (by omega))
  let _ := Fintype.ofFinite (periods S)
  let P := periods S
  have hn' (y : Chain H) : N (total P y) = (Fintype.card P : ℚ) • N y := by
    rw [Modular.total_apply,map_sum]
    simp only [shift,N_send,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  have ne : total P x ≠ 0 := by
    intro h
    have hh := hn' x
    rw [h,map_zero] at hh
    exact (smul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h0) hh.symm
  have e : alternate d (total P x) = total P x := by
    rw [Modular.total_apply,map_sum]
    exact Finset.sum_congr rfl fun g _ => by
      rw [shift,alternate_send _ (fun _ _ h => mul_right_cancel h),he]
  have nr : N (raw (total P x)) = 0 := by rw [total_raw,hn',hn,smul_zero]
  have h := partial_shift (by omega) (total_degree (U := P) hx) e ne nr hc.le (periods_within hw)
    (fun _ hg => shift_total hg x)
  obtain ⟨U,fin,hu,hr⟩ := finite_ratios (by omega : 3 ≤ S.card) h
  have hbd : bd (N x) = 0 := by rw [bd_N,bd_eq,hn]
  have ratios (s) (hs : s ∈ (raw x).support) (t) (ht : t ∈ (raw x).support) (_ : s.core = t.core) :
      s.head⁻¹ * t.head ∈ U :=
    hr _ (within_raw hw _ hs (mem_entries.mpr (vertex_head _)))
      _ (within_raw hw _ ht (mem_entries.mpr (vertex_head _)))
  obtain ⟨b,hb,eb,cb⟩ := fill_of_ratios U (by omega) hx rfl hbd ratios
  exact ⟨b,hb,eb,cb.trans (Nat.mul_le_mul_left _ (by omega))⟩

#print axioms finite_periods
#print axioms different_in_fibre
#print axioms shift_total
#print axioms periods_within
#print axioms orbit_fill

end WeightProof.Anchor
