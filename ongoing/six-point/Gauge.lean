import Overlap

/-!
# Matching right translations on an exterior witness

Each simplex may be replaced by a normalized, finitely supported rational
combination of its right translates. A raw face is determined by its core
and its first vertex. At a fixed first vertex outside the subgroup, common
weights over a cancelled core therefore cancel before normalization.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open Finset
open scoped Classical

namespace WeightProof.Gauge

variable {G H : Type} [Group G] [Group H] {J : G →* H}
  {d m : ℕ} {b : Chain H}

/-- The weights on each simplex sum to one. For each normalized face
and each head outside the subgroup, its weight must be the same at all
incidences and must vanish if this face occurs in the boundary. -/
def Matched (J : G →* H) (m : ℕ) (b : Chain H) : Prop :=
  ∃ μ : Slat H → H →₀ ℚ,
    (∑ s ∈ b.support, (μ s).support.card) ≤ m ∧
    (∀ s ∈ b.support, (∑ e ∈ (μ s).support, μ s e) = 1) ∧
    ∀ u : Slat H, ∀ h ∉ J.range, ∃ q : ℚ, (u ∈ (bd b).support → q = 0) ∧
      ∀ s ∈ b.support, ∀ f ∈ (raw (one s)).support, f.core = u →
        μ s (f.head⁻¹ * h) = q

private def mix (p : H →₀ ℚ) : Chain H →ₗ[ℚ] Chain H :=
  ∑ e ∈ p.support, p e • send (· * e)

private theorem mix_one (p : H →₀ ℚ) (s : Slat H) :
    mix p (one s) = p.mapDomain (fun e => s.tag e) := by
  simp only [mix, LinearMap.sum_apply, LinearMap.smul_apply, send_one]
  simp only [one, Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

private theorem mix_degree (p : H →₀ ℚ) {y : Chain H} (hy : y ∈ Degree H d) :
    mix p y ∈ Degree H d := by
  rw [mix, LinearMap.sum_apply]
  exact (Degree H d).sum_mem fun e _ => (Degree H d).smul_mem _ (send_degree _ hy)

private theorem mix_N (p : H →₀ ℚ) (hp : (∑ e ∈ p.support, p e) = 1) (y : Chain H) :
    N (mix p y) = N y := by
  simp only [mix, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, N_send,
    ← sum_smul, hp, one_smul]

private theorem raw_mix (p : H →₀ ℚ) (y : Chain H) :
    raw (mix p y) = mix p (raw y) := by
  simp only [mix, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, raw_send]

private theorem mix_entry (p : H →₀ ℚ) (f t : Slat H) :
    mix p (one f) t = p (f.head⁻¹ * t.head) * one f.core t.core := by
  rw [mix_one, one, Finsupp.single_apply]
  by_cases h : f.core = t.core
  · rw [ite_eq_left h, mul_one]
    have inj : Function.Injective (fun e => f.tag e) := by
      intro i j e
      have hh := congrArg head e
      rw [head_tag, head_tag] at hh
      exact mul_left_cancel hh
    have e : f.tag (f.head⁻¹ * t.head) = t := by
      rw [← tag_tag]
      change f.core.tag t.head = t
      rw [h, tag_core]
    exact (congrArg (p.mapDomain (fun r => f.tag r)) e).symm.trans
      (Finsupp.mapDomain_apply_of_injective inj p _)
  rw [ite_eq_right h, mul_zero]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨e, rfl⟩
  exact h (core_tag f e).symm

private theorem match_entry (p : H →₀ ℚ) (y : Chain H) (t : Slat H) (q : ℚ)
    (h : ∀ f ∈ y.support, f.core = t.core → p (f.head⁻¹ * t.head) = q) :
    mix p y t = q * N y t.core := by
  rw [expand y, map_sum, map_sum, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, mul_sum]
  apply sum_congr rfl
  intro f hf
  rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, N_one, mix_entry,
    smul_eq_mul, smul_eq_mul, mul_left_comm q]
  by_cases e : f.core = t.core
  · rw [h f hf e]
  · rw [one, Finsupp.single_eq_of_ne (Ne.symm e), mul_zero, mul_zero]
    simp

/-- Local head weights matching off the chosen subgroup suffice, even
if the cancelled faces do not match inside the subgroup. -/
theorem represented (hb : b ∈ Graded H (d+1)) (h : Matched J m b) :
    Overlap.Represented J d m b := by
  obtain ⟨μ, hc, hn, hm⟩ := h
  let x := ∑ s ∈ b.support, b s • mix (μ s) (one s)
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · apply (Degree H (d+1)).sum_mem
    intro s hs
    exact (Degree H (d+1)).smul_mem _ (mix_degree _
      (Finsupp.single_mem_supported _ _ ((Finsupp.mem_supported _ _).mp (graded_le hb) hs)))
  · unfold x
    rw [map_sum]
    refine Eq.trans (sum_congr rfl fun s hs => ?_) (expand b).symm
    rw [map_smul, mix_N _ (hn s hs), N_one, core_of_head ((Finsupp.mem_supported _ _).mp hb hs).2]
  · unfold x
    refine (card_le_card Finsupp.support_finsetSum).trans
      (card_biUnion_le.trans ((sum_le_sum fun s _ => ?_).trans hc))
    rw [mix_one]
    exact (card_le_card Finsupp.support_smul).trans (Cone.map_bound ..)
  · intro t ht
    by_contra ht'
    obtain ⟨q, hq, eq⟩ := hm t.core t.head ht'
    have hzero : q * bd b t.core = 0 := by
      by_cases h : t.core ∈ (bd b).support
      · rw [hq h, zero_mul]
      rw [Finsupp.notMem_support_iff.mp h, mul_zero]
    apply Finsupp.mem_support_iff.mp ht
    refine Eq.trans ?_ hzero
    unfold x
    conv_rhs => rw [expand b]
    rw [map_sum, map_sum, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, mul_sum]
    apply sum_congr rfl
    intro s hs
    rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, raw_mix,
      match_entry _ _ _ q (eq s hs), bd_eq, smul_eq_mul, smul_eq_mul, mul_left_comm q]

section Cosets

variable (U : Subgroup H) [Fintype U]

private def uniform (p : H) : H →₀ ℚ where
  support := univ.image (fun g : U => p * g.val)
  toFun e := if p⁻¹ * e ∈ U then (Fintype.card U : ℚ)⁻¹ else 0
  mem_support_toFun e := by
    have ne : (Fintype.card U : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mem_image]
    constructor
    · rintro ⟨g, _, rfl⟩
      rw [inv_mul_cancel_left, ite_eq_left g.prop]
      exact inv_ne_zero ne
    · intro he
      have h : p⁻¹ * e ∈ U := by
        by_contra hn
        exact he (ite_eq_right hn)
      exact ⟨⟨_, h⟩, mem_univ _, mul_inv_cancel_left p e⟩

private theorem uniform_size (p : H) :
    (uniform U p).support.card = Fintype.card U := by
  change (univ.image (fun g : U => p * g.val)).card = _
  rw [card_image_of_injective _ (fun i j e => Subtype.ext (mul_left_cancel e)), card_univ]

private theorem uniform_total (p : H) :
    (∑ e ∈ (uniform U p).support, uniform U p e) = 1 := by
  have ne : (Fintype.card U : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h (e : H) (he : e ∈ (uniform U p).support) :
      uniform U p e = (Fintype.card U : ℚ)⁻¹ := by
    obtain ⟨g, _, rfl⟩ := mem_image.mp (show e ∈ univ.image (fun g : U => p * g.val) from he)
    exact ite_eq_left (show p⁻¹ * (p * g.val) ∈ U by rw [inv_mul_cancel_left]; exact g.prop)
  rw [sum_congr rfl h, sum_const, uniform_size, nsmul_eq_mul, mul_inv_cancel₀ ne]

private theorem uniform_head (p y h : H) :
    uniform U p (y⁻¹ * h) =
      if (y * p)⁻¹ * h ∈ U then (Fintype.card U : ℚ)⁻¹ else 0 := by
  rw [mul_inv_rev, mul_assoc]
  rfl

/-- Average the offsets in the left cosets `η s * U`. At an interior
face the translated heads need only agree modulo the finite subgroup.
At a surviving face the whole coset must lie in the padded group. -/
theorem cosets (hb : b ∈ Graded H (d+1)) (hu : U ≤ J.range) (η : Slat H → H)
    (live : ∀ s ∈ b.support, ∀ f ∈ (raw (one s)).support,
      f.core ∈ (bd b).support → f.head * η s ∈ J.range)
    (same : ∀ s ∈ b.support, ∀ f ∈ (raw (one s)).support, f.core ∉ (bd b).support →
      ∀ t ∈ b.support, ∀ g ∈ (raw (one t)).support, f.core = g.core →
        (f.head * η s)⁻¹ * (g.head * η t) ∈ U) :
    Overlap.Represented J d (b.support.card * Fintype.card U) b := by
  apply represented hb
  refine ⟨fun s => uniform U (η s), ?_, fun s _ => uniform_total U (η s), ?_⟩
  · simp only [uniform_size, sum_const, smul_eq_mul, le_refl]
  intro u h hh
  by_cases hu' : u ∈ (bd b).support
  · refine ⟨0, fun _ => rfl, ?_⟩
    intro s hs f hf he
    have hin := live s hs f hf (he.symm ▸ hu')
    have hne : (f.head * η s)⁻¹ * h ∉ U := fun e =>
      hh ((J.range.mul_mem_cancel_left (J.range.inv_mem hin)).mp (hu e))
    rw [uniform_head, ite_eq_right hne]
  by_cases ex : ∃ t ∈ b.support, ∃ g ∈ (raw (one t)).support, g.core = u
  · obtain ⟨t, ht, g, hg, eg⟩ := ex
    refine ⟨uniform U (η t) (g.head⁻¹ * h), fun e => (hu' e).elim, ?_⟩
    intro s hs f hf ef
    have hm := same s hs f hf (ef.symm ▸ hu') t ht g hg (ef.trans eg.symm)
    have he := U.mul_mem_cancel_left (y := (g.head * η t)⁻¹ * h) hm
    rw [mul_assoc, mul_inv_cancel_left] at he
    rw [uniform_head, uniform_head, he]
  exact ⟨0, fun _ => rfl, fun s hs f hf e => (ex ⟨s, hs, f, hf, e⟩).elim⟩

end Cosets

/-- A single offset at each simplex has no support overhead. -/
theorem offsets (hb : b ∈ Graded H (d+1)) (η : Slat H → H)
    (live : ∀ s ∈ b.support, ∀ f ∈ (raw (one s)).support,
      f.core ∈ (bd b).support → f.head * η s ∈ J.range)
    (same : ∀ s ∈ b.support, ∀ f ∈ (raw (one s)).support, f.core ∉ (bd b).support →
      ∀ t ∈ b.support, ∀ g ∈ (raw (one t)).support, f.core = g.core →
        f.head * η s = g.head * η t) :
    Overlap.Represented J d b.support.card b := by
  have h := cosets (⊥ : Subgroup H) hb bot_le η live
    (fun s hs f hf hc t ht g hg he => by
      rw [same s hs f hf hc t ht g hg he, inv_mul_cancel]
      exact (⊥ : Subgroup H).one_mem)
  rwa [← Nat.card_eq_fintype_card, Subgroup.card_bot, mul_one] at h

/-- Start an offset at a face seen in the boundary. Across an interior
face transport it so that the two translated faces have equal heads. -/
inductive Reach (b : Chain H) : Slat H → H → Prop
  | start {s f} (hs : s ∈ b.support) (hf : f ∈ (raw (one s)).support)
      (hl : f.core ∈ (bd b).support) : Reach b s f.head⁻¹
  | cross {s f t g y} (hy : Reach b s y)
      (hf : f ∈ (raw (one s)).support) (hi : f.core ∉ (bd b).support)
      (ht : t ∈ b.support) (hg : g ∈ (raw (one t)).support) (he : f.core = g.core) :
      Reach b t (g.head⁻¹ * (f.head * y))

private theorem incidence {x : Chain H} {u : Slat H} (h : bd x u ≠ 0) :
    ∃ s ∈ x.support, ∃ f ∈ (raw (one s)).support, f.core = u := by
  have ht := Finsupp.mem_support_iff.mpr h
  rw [expand x, map_sum] at ht
  obtain ⟨s, hs, he⟩ := mem_biUnion.mp (Finsupp.support_finsetSum ht)
  rw [map_smul, bd_eq] at he
  exact ⟨s, hs, mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul he))⟩

private theorem unreachable (b : Chain H) :
    bd (b.filter (fun s => ¬ ∃ y, Reach b s y)) = 0 := by
  let P (s) := ∃ y, Reach b s y
  let x := b.filter (fun s => ¬ P s)
  let y := b.filter P
  have he : y + x = b := Finsupp.filter_add_filter_not b P
  change bd x = 0
  ext u
  rw [Finsupp.zero_apply]
  by_contra hn
  obtain ⟨s, hs, f, hf, rfl⟩ := incidence hn
  rw [show x = _ from rfl, Finsupp.support_filter] at hs
  obtain ⟨hb, hp⟩ := mem_filter.mp hs
  have h : f.core ∉ (bd b).support := fun hi => hp ⟨_, .start hb hf hi⟩
  have e := Finsupp.notMem_support_iff.mp h
  have ny : bd y f.core ≠ 0 := by
    intro hy
    rw [← he, map_add, Finsupp.add_apply, hy, zero_add] at e
    contradiction
  obtain ⟨t, ht, g, hg, heg⟩ := incidence ny
  rw [show y = _ from rfl, Finsupp.support_filter] at ht
  obtain ⟨_, _, hy⟩ := mem_filter.mp ht
  exact hp ⟨_, .cross hy hg (heg.symm ▸ h) hb hf heg⟩

/-- Ratios of the offsets arriving by different paths lie in `U`. -/
def Holonomy (b : Chain H) (U : Subgroup H) : Prop :=
  ∀ s ∈ b.support, ∀ x y, Reach b s x → Reach b s y → x⁻¹ * y ∈ U

open SixPoint.Elimination

variable {L : G →* H} {c : ℤ} {z : Chain G} {a : Chain (G × G)}

/-- Any component not touching the boundary would give a relation
supported on the exterior witness alone. A circuit with nonzero cycle
therefore has a path to each of its exterior simplices. -/
theorem reachable (hb : b ∈ Graded H (d+1)) (hc : Circuit d L J c z a b)
    (hz : z ≠ 0) : ∀ s ∈ b.support, ∃ y, Reach b s y := by
  let x := b.filter (fun s => ¬ ∃ y, Reach b s y)
  have sub : x.support ⊆ b.support := by
    unfold x
    rw [Finsupp.support_filter]
    exact filter_subset _ _
  have hx : x ∈ Graded H (d+1) :=
    (Finsupp.mem_supported _ _).mpr (fun _ hs => (Finsupp.mem_supported _ _).mp hb (sub hs))
  have hw : Witness d L J c 0 0 x :=
    ⟨zero_mem _, zero_mem _, hx, map_zero _, by simp, by
      rw [map_zero, map_zero, smul_zero, sub_zero]; exact unreachable b⟩
  obtain ⟨q, hq⟩ := hc 0 0 x hw (by simp) (by simp) sub
  have eq : (0 : Chain G) = q • z := congrArg Prod.fst hq
  rw [(smul_eq_zero.mp eq.symm).resolve_right hz, zero_smul] at hq
  have he : x = 0 := congrArg (fun y : Triple G H => y.2.2) hq
  intro s hs
  by_contra hn
  have hi : s ∈ x.support := by
    unfold x
    rw [Finsupp.support_filter]
    exact mem_filter.mpr ⟨hs, hn⟩
  rw [he, Finsupp.support_zero] at hi
  exact notMem_empty _ hi

/-- Bounded path differences allow one choice of offset per simplex,
averaged over the common finite subgroup. -/
theorem paths (U : Subgroup H) [Fintype U] (hu : U ≤ J.range) (hb : b ∈ Graded H (d+1))
    (reach : ∀ s ∈ b.support, ∃ y, Reach b s y) (h : Holonomy b U) :
    Overlap.Represented J d (b.support.card * Fintype.card U) b := by
  choose! η hη using reach
  apply cosets U hb hu η
  · intro s hs f hf hl
    have e := hu (h s hs _ _ (.start hs hf hl) (hη s hs))
    rwa [inv_inv] at e
  intro s hs f hf hi t ht g hg he
  have e := h t ht _ _ (.cross (hη s hs) hf hi ht hg he) (hη t ht)
  rwa [mul_inv_rev, inv_inv, mul_assoc] at e

/-- For a nonzero circuit the path difference test alone suffices. -/
theorem circuit (U : Subgroup H) [Fintype U] (hu : U ≤ J.range) (hb : b ∈ Graded H (d+1))
    (hc : Circuit d L J c z a b) (hz : z ≠ 0) (h : Holonomy b U) :
    Overlap.Represented J d (b.support.card * Fintype.card U) b :=
  paths U hu hb (reachable hb hc hz) h

#print axioms represented
#print axioms cosets
#print axioms offsets
#print axioms reachable
#print axioms paths
#print axioms circuit

end WeightProof.Gauge
