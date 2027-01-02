import Specialize

/-!
Keep the original filling cost in the ultrafilter argument of Compact.reflect_fill.
The rational coefficients may vary with the index. The patterns are compared on the filling support as well as on its faces.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.AbelianGrowth WeightProof.PatternTransfer
open Filter SixPoint.Elimination
open scoped Classical

namespace WeightProof.Jets

local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {d n m : ℕ}

variable {G K : Type} [Group G] [Group K] {A : ℕ → Type} [∀ i, Group (A i)]

theorem cost_of_pattern (p : G →* K) {H : Type} [Group H] (q : G →* H)
    (T : Finset (Slat G)) (eq : ∀ s t, pattern T p s t → pattern T q s t)
    (z : Chain G) (hz : z ∈ On T) : (push q z).support.card ≤ (push p z).support.card := by
  let f := Slat.map p
  let g := Slat.map q
  let r (y : Slat K) := if hy : ∃ t : T, f t = y then g hy.choose else .tip 1
  have fact : Finsupp.mapDomain g z = Finsupp.mapDomain (r ∘ f) z := by
    refine Finsupp.mapDomain_congr fun s hs => ?_
    let t : T := ⟨s, (Finsupp.mem_supported _ _).mp hz hs⟩
    have e : ∃ x : T, f x = f s := ⟨t, rfl⟩
    rw [Function.comp_apply, show r (f s) = g e.choose from dite_eq_left e]
    exact eq t e.choose e.choose_spec.symm
  change (Finsupp.mapDomain g z).support.card ≤ (Finsupp.mapDomain f z).support.card
  rw [fact, Finsupp.mapDomain_comp]
  exact (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le

theorem tuple_eq {I : Type} {A : I → Type} [∀ i, Group (A i)] (U : Ultrafilter I) (q : G →* K) (p : ∀ i, G →* A i)
    (h : ∀ x y, q x = q y ↔ ∀ᶠ i in (U : Filter I), p i x = p i y)
    (s t : Slat G) :
    s.map q = t.map q ↔ ∀ᶠ i in (U : Filter I), s.map (p i) = t.map (p i) := by
  have hU : (U : Filter I) ≠ ⊥ := NeBot.ne inferInstance
  induction s generalizing t with
  | tip a => cases t <;> simp [Slat.map, h, hU]
  | add a s ih => cases t <;> simp [Slat.map, h, ih, hU, eventually_and]


theorem cost_control (q : G →* K) (p : ∀ i, G →* A i)
    (h : ∀ x y, q x = q y ↔ ∀ᶠ i in 𝓤, p i x = p i y) (T : Finset (Slat G)) :
    ∀ᶠ i in 𝓤, ∀ v ∈ On T, (push q v).support.card ≤ (push (p i) v).support.card := by
  have good : ∀ᶠ i in 𝓤, ∀ s t, pattern T (p i) s t → pattern T q s t := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun t => ?_
    by_cases b : pattern T q s t
    · exact Eventually.of_forall (fun _ _ => b)
    have he : ¬ ∀ᶠ i in 𝓤, pattern T (p i) s t := mt (tuple_eq UF q p h s t).mpr b
    exact (Ultrafilter.eventually_not.mpr he).mono fun _ hi hc => (hi hc).elim
  exact good.mono fun i hi => cost_of_pattern (p i) q T hi

theorem cost_in_limit (q : G →* K) (p : ∀ i, G →* A i)
    (h : ∀ x y, q x = q y ↔ ∀ᶠ i in 𝓤, p i x = p i y)
    (surj : ∀ a : ∀ i, A i, ∃ g : G, ∀ i, p i g = a i)
    (z : Chain G) {B : ℕ} (hf : ∀ᶠ i in 𝓤, Filled d B (push (p i) z)) :
    Filled d B (push q z) := by
  have all (i : ℕ) : ∃ v ∈ Graded (A i) (d+1), v.support.card ≤ B ∧
      (Filled d B (push (p i) z) → bd v = push (p i) z) := by
    by_cases hw : Filled d B (push (p i) z)
    · obtain ⟨v, hv, he, hc⟩ := hw
      exact ⟨v, hv, hc, fun _ => he⟩
    exact ⟨0, zero_mem _, by simp, fun ht => (hw ht).elim⟩
  choose v hv hc he using all
  obtain ⟨T, V, hV⟩ := lift_family p surj v hv hc
  obtain ⟨D, hD⟩ := image_on bd T
  have l : On D ≤ On (D ∪ z.support) := Finsupp.supported_mono Finset.subset_union_left
  have r : z ∈ On (D ∪ z.support) :=
    (Finsupp.mem_supported _ _).mpr Finset.subset_union_right
  obtain ⟨i, hi, hfill, hcost⟩ := ((eventually_push q p h (D ∪ z.support)).and
    (hf.and (cost_control q p h T))).exists
  obtain ⟨h₁, h₂, h₃⟩ := hV i
  have hc' := (hi _ ((On _).sub_mem (l (hD _ h₂)) r)).mpr (by
    rw [map_sub, ← bd_push, h₃, he i hfill, sub_self])
  rw [map_sub, ← bd_push, sub_eq_zero] at hc'
  exact ⟨_, push_graded _ h₁, hc', (hcost _ h₂).trans (by rw [h₃]; exact hc i)⟩

#print axioms cost_of_pattern
#print axioms tuple_eq
#print axioms cost_control
#print axioms cost_in_limit

end WeightProof.Jets
