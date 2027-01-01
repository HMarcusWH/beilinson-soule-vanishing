import Progression

/-!
# Bounded progressions modulo a finite subgroup

In each fibre of the normalization map, replace each surviving face by a
translate with head in a short progression. This preserves its average
over a fixed finite subgroup. When the common step normalizes that
subgroup, the resulting difference equation survives averaging too.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open scoped Classical

namespace WeightProof.Coset

open Modular

variable {G : Type} [Group G] {d m k L : ℕ} {t : G}

/-- Each fibre has its own origin. All steps are powers of the same element
and all translation errors lie in the same subgroup. -/
def Covered (U : Subgroup G) (x : Chain G) (t : G) (L : ℕ) : Prop :=
  ∃ p : Slat G → G, ∀ s ∈ x.support, ∃ j : ℕ, j ≤ L ∧
    (p s.core * t^j)⁻¹ * s.head ∈ U

variable (U : Subgroup G) [Fintype U]

private theorem commute (ht : t ∈ Subgroup.normalizer (U : Set G)) (x : Chain G) :
    total U (shift t x) = shift t (total U x) := by
  let e := (U.normalizerMonoidHom ⟨t, ht⟩).toEquiv
  rw [Modular.total_apply, Modular.total_apply, map_sum]
  simp only [← shift_mul]
  refine Eq.trans ?_ (Equiv.sum_comp e (fun a : U => shift (a.val * t) x))
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (e a).val = t * a.val * t⁻¹ := rfl
  rw [h, inv_mul_cancel_right]

private def avg : Chain G →ₗ[ℚ] Chain G :=
  (Fintype.card U : ℚ)⁻¹ • total U

private theorem avg_cost (x : Chain G) :
    (avg U x).support.card ≤ x.support.card * Fintype.card U := by
  rw [avg, LinearMap.smul_apply, Modular.total_apply, Nat.mul_comm, ← Finset.card_univ]
  refine (Finset.card_le_card Finsupp.support_smul).trans <|
    (Finset.card_le_card Finsupp.support_finsetSum).trans <|
    Finset.card_biUnion_le_card_mul _ _ _ fun a _ => ?_
  exact (Finset.card_le_card (Finsupp.mapDomain_support (f := Slat.map (· * a.val)))).trans
    Finset.card_image_le

private theorem avg_degree {x : Chain G} (h : x ∈ Degree G d) :
    avg U x ∈ Degree G d :=
  (Degree G d).smul_mem _ (total_degree (U := U) h)

private theorem normalize (x : Chain G) : N (avg U x) = N x := by
  rw [avg, LinearMap.smul_apply, map_smul, Modular.total_apply, map_sum]
  simp only [shift, N_send, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _

/-- Move the heads to actual progressions, without changing the averaged
chain, the normalized chain, or increasing the support. -/
theorem representatives {x : Chain G} (hx : x ∈ Degree G d) (h : Covered U x t L) :
    ∃ y ∈ Degree G d, Progression.Covered y t L ∧ total U y = total U x ∧
      N y = N x ∧ y.support.card ≤ x.support.card := by
  obtain ⟨p, hp⟩ := h
  choose! j hj he using hp
  let a (s : Slat G) := s.head⁻¹ * (p s.core * t^(j s))
  let f (s : Slat G) := s.tag (a s)
  let M := Finsupp.lmapDomain ℚ ℚ f
  have oneM (s : Slat G) : M (one s) = one (f s) := Finsupp.mapDomain_single
  refine ⟨M x, by_support M hx ?_, ⟨p, ?_⟩, ?_, ?_, ?_⟩
  · intro s hs
    rw [oneM]
    exact Finsupp.single_mem_supported _ _ ((len_tag ..).trans hs)
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (f := f) hr)
    refine ⟨j s, hj s hs, ?_⟩
    unfold f a
    rw [head_tag, core_tag, mul_inv_cancel_left]
  · rw [expand x]
    simp only [map_sum, map_smul, oneM]
    refine Finset.sum_congr rfl fun s hs => ?_
    have ha : a s ∈ U := by simpa only [a, mul_inv_rev, inv_inv] using U.inv_mem (he s hs)
    have es : one (f s) = shift (a s) (one s) := (send_one _ _).symm
    rw [es, total_shift ha]
  · rw [expand x]
    simp only [map_sum, map_smul, oneM, N_one, f, core_tag]
  · exact (Finset.card_le_card (Finsupp.mapDomain_support (f := f))).trans Finset.card_image_le

/-- The factor |U| enters the input and the correction supports just
once each. The order of the step t can be arbitrarily large. -/
theorem fill_progression (hd : 2 ≤ d) (hk : Fintype.card U ≤ k)
    {z : Chain G} (hz : z ∈ Cycle G d) (hm : z.support.card ≤ m)
    (ht : t ∈ Subgroup.normalizer (U : Set G)) (h : Covered U (raw z) t L) :
    ∃ v ∈ Graded G (d + 1), bd v = z ∧ v.support.card ≤ Progression.bound d (m*k) L := by
  obtain ⟨x, hx, hp, he, hn, hc⟩ := representatives U (raw_degree (graded_le hz.1)) h
  have hn' : N x = 0 := by rw [hn, ← bd_eq]; exact hz.2
  obtain ⟨w, hw, hdiff, hwc⟩ := Progression.difference hx hn' hp
  have e : shift t (avg U w) - avg U w = raw (avg U z) := by
    simp only [avg, LinearMap.smul_apply, map_smul, ← smul_sub, ← commute U ht,
      ← map_sub, hdiff, he, total_raw]
  obtain ⟨v, hv, eb, cv⟩ := Progression.fill_difference hd
    (avg_degree U (graded_le hz.1)) (avg_degree U hw) t e
  have cy := (avg_cost U z).trans (Nat.mul_le_mul hm hk)
  have cw : (avg U w).support.card ≤ m * k * (d+1) * L := by
    have hc' := hc.trans ((Cone.raw_bound (graded_le hz.1)).trans
      (Nat.mul_le_mul_right _ hm))
    have hw' := hwc.trans (Nat.mul_le_mul_right _ hc')
    refine (avg_cost U w).trans ((Nat.mul_le_mul hw' hk).trans ?_)
    rw [Nat.mul_right_comm _ L k, Nat.mul_right_comm m (d+1) k]
  rw [normalize, N_eq hz.1] at eb
  exact ⟨v, hv, eb, cv.trans (max_le_max
    (Nat.add_le_add cy (Nat.mul_le_mul_left 2 cw))
    (Nat.mul_le_mul cy (Nat.mul_le_mul_right _ cw)))⟩

/-- Two cosets of a bounded normal subgroup suffice, without any bound
on the ambient group. -/
theorem fill (d m k : ℕ) (hd : 2 ≤ d) :
    ∃ B, ∀ (G : Type) [Group G] (U : Subgroup G) [U.Normal] [Fintype U],
      Fintype.card U ≤ k → ∀ (z : Chain G), z ∈ Cycle G d → z.support.card ≤ m →
      ∀ t : G, (∀ s ∈ (raw z).support, s.head ∈ U ∨ t⁻¹ * s.head ∈ U) →
      ∃ v ∈ Graded G (d+1), bd v = z ∧ v.support.card ≤ B := by
  refine ⟨Progression.bound d (m*k) 1, ?_⟩
  intro G _ U _ _ hk z hz hm t ht
  have htU : t ∈ Subgroup.normalizer (U : Set G) := by
    rw [Subgroup.normalizer_eq_top]
    exact Subgroup.mem_top t
  refine fill_progression U hd hk hz hm htU ⟨fun _ => 1, ?_⟩
  intro s hs
  rcases ht s hs with h | h
  · exact ⟨0, Nat.zero_le _, by simpa only [one_mul, pow_zero, inv_one] using h⟩
  · exact ⟨1, le_rfl, by simpa only [one_mul, pow_one] using h⟩

#print axioms representatives
#print axioms fill_progression
#print axioms fill

end WeightProof.Coset
