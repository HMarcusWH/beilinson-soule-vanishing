import Abelian
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite

/-!
# Transferring finite bar equations through an ultrafilter

For a fixed finite set of rows, the equality relation on their images
stabilizes along the ultrafilter. Thus the same indices work for all
rational coefficient choices at once. No bounds on numerators or
denominators are required.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open Filter WeightProof.AbelianGrowth

namespace WeightProof.PatternTransfer

variable {G K : Type} [Group G] [Group K] {I : Type} {A : I → Type} [∀ i, Group (A i)]

private theorem slat_eq (U : Ultrafilter I) (q : G →* K) (p : ∀ i, G →* A i)
    (h : ∀ x y, q x = q y ↔ ∀ᶠ i in (U : Filter I), p i x = p i y)
    (s t : Slat G) :
    s.map q = t.map q ↔ ∀ᶠ i in (U : Filter I), s.map (p i) = t.map (p i) := by
  have hU : (U : Filter I) ≠ ⊥ := NeBot.ne inferInstance
  induction s generalizing t with
  | tip a => cases t <;> simp [Slat.map, h, hU]
  | add a s ih => cases t <;> simp [Slat.map, h, ih, hU, eventually_and]

/-- Equality in the limit detects all zero chains supported on the
given finite set, simultaneously for arbitrary rational coefficients. -/
theorem eventually_push_of_ultrafilter (U : Ultrafilter I) (q : G →* K) (p : ∀ i, G →* A i)
    (h : ∀ x y, q x = q y ↔ ∀ᶠ i in (U : Filter I), p i x = p i y)
    (T : Finset (Slat G)) :
    ∀ᶠ i in (U : Filter I), ∀ z ∈ On T, push q z = 0 ↔ push (p i) z = 0 := by
  have same : ∀ᶠ i in (U : Filter I), ∀ s t, pattern T q s t ↔ pattern T (p i) s t := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun t => ?_
    have e : pattern T q s t ↔ ∀ᶠ i in (U : Filter I), pattern T (p i) s t :=
      slat_eq U q p h s t
    by_cases b : pattern T q s t
    · exact (e.mp b).mono fun _ hb => iff_of_true b hb
    · exact (Ultrafilter.eventually_not.mpr (mt e.mpr b)).mono fun _ hb => iff_of_false b hb
  refine same.mono fun i hi z hz => ?_
  exact ⟨push_zero_of_pattern q (p i) T (fun s t => (hi s t).mp) z hz,
    push_zero_of_pattern (p i) q T (fun s t => (hi s t).mpr) z hz⟩

/-- Specialization to the fixed free ultrafilter on the natural numbers. -/
theorem eventually_push {A : ℕ → Type} [∀ i, Group (A i)] (q : G →* K)
    (p : ∀ i, G →* A i)
    (h : ∀ x y, q x = q y ↔ ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), p i x = p i y)
    (T : Finset (Slat G)) :
    ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∀ z ∈ On T, push q z = 0 ↔ push (p i) z = 0 :=
  eventually_push_of_ultrafilter (hyperfilter ℕ) q p h T

/-- A set-theoretic section of a group surjection, followed by orbit
normalization, lifts all graded chains supported on a fixed set.
The section need not preserve multiplication. -/
theorem lift_support (q : G →* K) (hq : Function.Surjective q) (d : ℕ)
    (T : Finset (Slat K)) :
    ∃ U : Finset (Slat G), ∀ x ∈ Graded K d, x.support ⊆ T →
      ∃ y ∈ Graded G d, y ∈ On U ∧ push q y = x := by
  let r := Function.surjInv hq
  obtain ⟨U, hU⟩ := image_on (N.comp (send r)) T
  refine ⟨U, fun x hx ht => ⟨N (send r x), N_graded (send_degree r (graded_le hx)),
    hU _ ((Finsupp.mem_supported _ _).mpr ht), ?_⟩⟩
  rw [← N_push]
  change N (send q (send r x)) = x
  rw [send_send, show (q ∘ r) = id from Function.comp_surjInv hq, send_id, N_eq hx]

/-- The common support of fillings in the quotient lifts to a common
support upstairs. Transfer of the boundary equation then supplies one
bound valid on an ultrafilter-large set of coordinates, independently
of the coefficients of the input. -/
theorem eventually_fill (U : Ultrafilter I) (q : G →* K) (p : ∀ i, G →* A i)
    (h : ∀ x y, q x = q y ↔ ∀ᶠ i in (U : Filter I), p i x = p i y)
    (hq : Function.Surjective q) (d : ℕ) (T : Finset (Slat G)) :
    ∃ B : ℕ, ∀ᶠ i in (U : Filter I), ∀ z ∈ On T, push q z ∈ Boundary K d →
      ∃ u ∈ Graded (A i) (d + 1), bd u = push (p i) z ∧ u.support.card ≤ B := by
  classical
  obtain ⟨S, hS⟩ := image_on (push q) T
  obtain ⟨V, hV⟩ := finite_fillings d S
  obtain ⟨W, hW⟩ := lift_support q hq (d + 1) V
  obtain ⟨D, hD⟩ := image_on bd W
  have l : On D ≤ On (D ∪ T) := Finsupp.supported_mono Finset.subset_union_left
  have r : On T ≤ On (D ∪ T) := Finsupp.supported_mono Finset.subset_union_right
  refine ⟨W.card, (eventually_push_of_ultrafilter U q p h (D ∪ T)).mono ?_⟩
  intro i hi z hz hb
  obtain ⟨v, hv, ev, sv⟩ := hV _ hb ((Finsupp.mem_supported _ _).mp (hS z hz))
  obtain ⟨w, hw, sw, ew⟩ := hW _ hv sv
  have e : push q (bd w - z) = 0 := by
    rw [map_sub, ← bd_push, ew, ev, sub_self]
  have eq := (hi _ ((On (D ∪ T)).sub_mem (l (hD w sw)) (r hz))).mp e
  rw [map_sub, ← bd_push, sub_eq_zero] at eq
  exact ⟨push (p i) w, push_graded _ hw, eq,
    (push_cost _ _).trans (Finset.card_le_card ((Finsupp.mem_supported _ _).mp sw))⟩

#print axioms eventually_push_of_ultrafilter
#print axioms eventually_push
#print axioms lift_support
#print axioms eventually_fill

end WeightProof.PatternTransfer
