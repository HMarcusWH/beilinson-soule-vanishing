import WeightProof.Local

/-!
Quantitative coning for the homogeneous bar complex in Stable.md.

A lift is a chain of tuples before taking right coinvariants. A
cycle lift and an ordinary filling give one another with a loss of at most
the number of faces of an output simplex. A finite subgroup need only
average out the raw boundary of the chosen representatives.
-/

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open scoped Classical

namespace WeightProof.Cone

variable {G : Type} {d : ℕ}

theorem map_bound {I J : Type} (f : I → J) (z : I →₀ ℚ) :
    (z.mapDomain f).support.card ≤ z.support.card :=
  (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le

theorem sum_bound {I J : Type} (s : Finset I) (f : I → J →₀ ℚ) (k : ℕ)
    (h : ∀ i ∈ s, (f i).support.card ≤ k) :
    (∑ i ∈ s, f i).support.card ≤ s.card * k := by
  refine (Finset.card_le_card Finsupp.support_finsetSum).trans
    (Finset.card_biUnion_le.trans ?_)
  simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum h

theorem sub_bound (x y : Chain G) :
    (x - y).support.card ≤ x.support.card + y.support.card :=
  (Finset.card_le_card Finsupp.support_sub).trans (Finset.card_union_le _ _)

theorem one_bound (s : Slat G) : (one s).support.card ≤ 1 :=
  (Finset.card_le_card Finsupp.support_single_subset).trans (Finset.card_singleton s).le

private theorem face_bound (s : Slat G) : (raw (one s)).support.card ≤ s.len + 1 := by
  induction s with
  | tip v =>
    simp [raw_one, bord]
  | add v s ih =>
    rw [← cone_one, raw_cone, ε_one, len]
    have h₁ := (sub_bound (one s) (cone v (raw (one s)))).trans
      (Nat.add_le_add (one_bound s) ((map_bound (add v) _).trans ih))
    cases s with
    | tip t =>
      rw [raw_one, bord, map_zero, map_zero, sub_zero, len]
      exact (sub_bound _ _).trans (Nat.add_le_add (one_bound _)
        ((Finset.card_le_card Finsupp.support_smul).trans (one_bound _)))
    | add w t =>
      rw [aug, Int.cast_zero, zero_smul, sub_zero]
      exact h₁.trans (Nat.add_comm ..).le

/-- Count faces before any cancellation. Repetitions are permitted. -/
theorem raw_bound {z : Chain G} (hz : z ∈ Degree G d) :
    (raw z).support.card ≤ z.support.card * (d+1) := by
  calc
    _ = (∑ s ∈ z.support, z s • raw (one s)).support.card := by
      exact congrArg (fun x : Chain G => x.support.card)
        ((congrArg raw (expand z)).trans (by simp only [map_sum, map_smul]))
    _ ≤ _ := sum_bound _ _ _ fun s hs => by
      have e : s.len = d := (Finsupp.mem_supported _ _).mp hz hs
      exact (Finset.card_le_card Finsupp.support_smul).trans ((face_bound s).trans
        (by rw [e]))

variable [Group G]

/-- Every filling gives a cycle lift at a cost of at most `d+2` per term. -/
theorem lift_of_fill {u z : Chain G} (hu : u ∈ Graded G (d+1)) (h : bd u = z) :
    ∃ y ∈ Degree G d, raw y = 0 ∧ N y = z ∧
      y.support.card ≤ u.support.card * (d+2) :=
  ⟨raw u, raw_degree (graded_le hu), raw_raw u, (bd_eq u).symm.trans h,
    raw_bound (graded_le hu)⟩

/-- Cone a cycle lift once and project. The cost does not increase. -/
theorem fill_of_lift (hd : 0 < d) {y z : Chain G} (hy : y ∈ Degree G d)
    (hr : raw y = 0) (hn : N y = z) :
    ∃ u ∈ Graded G (d+1), bd u = z ∧ u.support.card ≤ y.support.card := by
  refine ⟨N (cone 1 y), N_graded (cone_degree _ hy), ?_, ?_⟩
  · rw [bd_N, bd_eq, raw_fills hd hy hr, hn]
  · exact (map_bound core _).trans (map_bound (add 1) y)

/-- For an arbitrary family of targets, even in varying groups, uniformly
bounded support is equivalent to uniformly bounded homogeneous cycle lifts. -/
theorem uniform_iff {I : Type*} (H : I → Type) [∀ i, Group (H i)]
    (z : ∀ i, Chain (H i)) (hd : 0 < d) :
    (∃ k : ℕ, ∀ i, ∃ u ∈ Graded (H i) (d+1), bd u = z i ∧ u.support.card ≤ k) ↔
    (∃ k : ℕ, ∀ i, ∃ y ∈ Degree (H i) d, raw y = 0 ∧ N y = z i ∧ y.support.card ≤ k) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k * (d+2), fun i => ?_⟩
    obtain ⟨u, hu, hb, hs⟩ := hk i
    obtain ⟨y, hy, hr, hn, hc⟩ := lift_of_fill hu hb
    exact ⟨y, hy, hr, hn, hc.trans (Nat.mul_le_mul_right _ hs)⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, fun i => ?_⟩
    obtain ⟨y, hy, hr, hn, hs⟩ := hk i
    obtain ⟨u, hu, hb, hc⟩ := fill_of_lift hd hy hr hn
    exact ⟨u, hu, hb, hc.trans hs⟩

open Modular

/-- A finite subgroup may average *any* representatives. Its order only
multiplies the number of terms in that choice of representatives. -/
theorem fill_of_average (U : Subgroup G) [Fintype U] (hd : 0 < d)
    {y z : Chain G} (hy : y ∈ Degree G d) (hn : N y = z) (hr : total U (raw y) = 0) :
    ∃ u ∈ Graded G (d+1), bd u = z ∧
      u.support.card ≤ y.support.card * Fintype.card U := by
  let c := (Fintype.card U : ℚ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := (Degree G d).smul_mem c⁻¹ (total_degree (U := U) hy)
  have h₁ : raw (c⁻¹ • total U y) = 0 := by rw [map_smul, total_raw, hr, smul_zero]
  have h₂ : N (c⁻¹ • total U y) = z := by
    rw [map_smul, Modular.total_apply, map_sum]
    simp only [shift, N_send, hn, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℚ]
    exact inv_smul_smul₀ hc _
  obtain ⟨u, hu, hb, hs⟩ := fill_of_lift hd h h₁ h₂
  refine ⟨u, hu, hb, hs.trans ((Finset.card_le_card Finsupp.support_smul).trans ?_)⟩
  rw [Modular.total_apply, Nat.mul_comm, ← Finset.card_univ]
  exact sum_bound _ _ _ fun a _ => map_bound (Slat.map (· * a.val)) y

/-- Test the subgroup using just ratios of heads of faces with the same core.
One may choose representatives before applying the test. -/
theorem fill_of_ratios (U : Subgroup G) [Fintype U] (hd : 0 < d)
    {y z : Chain G} (hy : y ∈ Degree G d) (hn : N y = z) (hz : bd z = 0)
    (hu : ∀ s ∈ (raw y).support, ∀ t ∈ (raw y).support, s.core = t.core →
      s.head⁻¹ * t.head ∈ U) :
    ∃ u ∈ Graded G (d+1), bd u = z ∧
      u.support.card ≤ y.support.card * Fintype.card U := by
  refine fill_of_average U hd hy hn ?_
  have h : N (raw y) = 0 := by rw [← bd_eq, ← bd_N, hn, hz]
  -- Pick a head separately in each nonempty fibre of core.
  let live (s : Slat G) := ∃ t ∈ (raw y).support, t.core = s
  let rep (s : Slat G) := if h : live s then h.choose else s
  let T := Finsupp.linearCombination ℚ (fun s : Slat G => total U (one (rep s)))
  have e : total U (raw y) = T (N (raw y)) := by
    rw [expand (raw y)]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hl : live s.core := ⟨s, hs, rfl⟩
    have hr : rep s.core ∈ (raw y).support ∧ (rep s.core).core = s.core := by
      rw [show rep s.core = hl.choose by simp only [rep, dite_eq_left hl]]
      exact hl.choose_spec
    let t := rep s.core
    have hh := hu s hs t hr.1 hr.2.symm
    have ht : shift (s.head⁻¹ * t.head) (one s) = one t := by
      have eq : s.tag (s.head⁻¹ * t.head) = t := by
        rw [← tag_tag]
        change s.core.tag t.head = t
        rw [show s.core = t.core from hr.2.symm, tag_core]
      exact (send_one _ _).trans (congrArg one eq)
    have hT : T (one s.core) = total U (one t) := by
      unfold T
      rw [one, Finsupp.linearCombination_single, one_smul]
    rw [N_one, hT, ← ht, total_shift hh]
  rw [e, h, map_zero]

/-- Only the surviving face heads need to lie in the averaging subgroup. -/
theorem fill (U : Subgroup G) [Fintype U] (hd : 0 < d)
    {z : Chain G} (hz : z ∈ Cycle G d) (hu : ∀ s ∈ (raw z).support, s.head ∈ U) :
    ∃ u ∈ Graded G (d+1), bd u = z ∧
      u.support.card ≤ z.support.card * Fintype.card U := by
  exact fill_of_ratios U hd (graded_le hz.1) (N_eq hz.1) hz.2
    (fun s hs t ht _ => U.mul_mem (U.inv_mem (hu s hs)) (hu t ht))

/-- For normalized simplices only the second vertex can introduce a
nontrivial head. Thus fixed input support and a bounded subgroup of second
vertices give a bound independent of the ambient group. -/
theorem fill_of_seconds (U : Subgroup G) [Fintype U] (hd : 0 < d) {m k : ℕ}
    {z : Chain G} (hz : z ∈ Cycle G d) (hm : z.support.card ≤ m)
    (hk : Fintype.card U ≤ k) (hu : ∀ v s, add v s ∈ z.support → s.head ∈ U) :
    ∃ u ∈ Graded G (d+1), bd u = z ∧ u.support.card ≤ m * k := by
  have h : ∀ t ∈ (raw z).support, t.head ∈ U := by
    intro t ht
    rw [expand z, map_sum] at ht
    obtain ⟨s, hs, hs'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
    rw [map_smul, raw_one] at hs'
    have hb := Finsupp.mem_support_iff.mp (Finsupp.support_smul hs')
    rw [ofIntegral_apply, Int.cast_ne_zero] at hb
    have hh : s.head = 1 := ((Finsupp.mem_supported _ _).mp hz.1 hs).2
    have h₁ : s.head ∈ U := hh.symm ▸ U.one_mem
    cases touches_bord hb with
    | first => exact hu _ _ hs
    | second => exact h₁
    | later => exact h₁
  obtain ⟨u, hg, hb, hc⟩ := fill U hd hz h
  exact ⟨u, hg, hb, hc.trans (Nat.mul_le_mul hm hk)⟩

/-- Ambient finite-group bound, without a primitive or exterior hypothesis. -/
theorem fill_finite [Fintype G] (hd : 0 < d) {z : Chain G} (hz : z ∈ Cycle G d) :
    ∃ u ∈ Graded G (d+1), bd u = z ∧
      u.support.card ≤ z.support.card * Fintype.card G := by
  have h := fill ⊤ hd hz (fun _ _ => Subgroup.mem_top _)
  simpa only [← Nat.card_eq_fintype_card, Subgroup.card_top] using h

#print axioms map_bound
#print axioms sum_bound
#print axioms sub_bound
#print axioms one_bound
#print axioms raw_bound
#print axioms lift_of_fill
#print axioms fill_of_lift
#print axioms uniform_iff
#print axioms fill_of_average
#print axioms fill_of_ratios
#print axioms fill
#print axioms fill_of_seconds
#print axioms fill_finite

end WeightProof.Cone
