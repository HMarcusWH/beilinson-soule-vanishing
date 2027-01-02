import TwinTransfer

/-!
Support as well as equality transfers through a common pattern of normalized rows.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Spread

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton


open Filter SixPoint.Elimination PatternTransfer AbelianGrowth Compact
local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {R S : Type} [CommRing R] [CommRing S]


open WeightProof.FieldTest

variable {E K : Type} [Field E] [Field K] {T : Test r n}

open WeightProof.Twin
theorem pushed_card [Group P] (p : G →* P) (q : G →* H)
    (T : Finset (Slat G)) (eq : ∀ s t, pattern T p s t → pattern T q s t)
    (z : Chain G) (hz : z ∈ On T) :
    (push q z).support.card ≤ (push p z).support.card := by
  let f := Slat.map p
  let g := Slat.map q
  let r (y : Slat P) := if hy : ∃ t : T, f t = y then g hy.choose else .tip 1
  have fact : Finsupp.mapDomain g z = Finsupp.mapDomain (r ∘ f) z := by
    refine Finsupp.mapDomain_congr fun s hs => ?_
    let t : T := ⟨s, (Finsupp.mem_supported _ _).mp hz hs⟩
    have e : ∃ x : T, f x = f s := ⟨t, rfl⟩
    rw [Function.comp_apply, show r (f s) = g e.choose from dite_eq_left e]
    exact eq t e.choose e.choose_spec.symm
  change (Finsupp.mapDomain g z).support.card ≤ (Finsupp.mapDomain f z).support.card
  rw [fact,Finsupp.mapDomain_comp]
  exact map_bound r _

theorem slat_iff {A : ℕ → Type} [∀ i, Group (A i)] (q : G →* H) (p : ∀ i, G →* A i)
    (h : ∀ x y, q x = q y ↔ ∀ᶠ i in 𝓤, p i x = p i y)
    (s t : Slat G) : s.map q = t.map q ↔ ∀ᶠ i in 𝓤, s.map (p i) = t.map (p i) := by
  have hU : 𝓤 ≠ ⊥ := NeBot.ne inferInstance
  induction s generalizing t with
  | tip a => cases t <;> simp [Slat.map, h, hU]
  | add a s ih => cases t <;> simp [Slat.map, h, ih, hU, eventually_and]

theorem limit_cost {A : ℕ → Type} [∀ i, Group (A i)] (q : G →* H) (p : ∀ i, G →* A i)
    (h : ∀ x y, q x = q y ↔ ∀ᶠ i in 𝓤, p i x = p i y) (D : Finset (Slat G)) :
    ∀ᶠ i in 𝓤, ∀ z ∈ On D, (push q z).support.card ≤ (push (p i) z).support.card := by
  have same : ∀ᶠ i in 𝓤, ∀ s t, pattern D (p i) s t → pattern D q s t := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun t => ?_
    have e : pattern D q s t ↔ ∀ᶠ i in 𝓤, pattern D (p i) s t := slat_iff q p h s t
    by_cases b : pattern D q s t
    · exact Eventually.of_forall fun _ _ => b
    exact (Ultrafilter.eventually_not.mpr (mt e.mpr b)).mono fun _ hb he => (hb he).elim
  exact same.mono fun i hi => pushed_card (p i) q D hi

#print axioms pushed_card
#print axioms slat_iff
#print axioms limit_cost

end WeightProof.Spread
