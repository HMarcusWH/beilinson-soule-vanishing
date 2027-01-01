import PatternTransfer
import Residue
import Growth
import WeightProof.Change

/-!
# Simultaneous transfer of the three bar equations

The cycle, diagonal and exterior equations live in three different
groups. Each equation uses only finitely many rows once the three sets
of input simplices are fixed. Intersect the three sets of good indices
before choosing any rational coefficients.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open Filter PolyRep SixPoint.Elimination WeightProof.AbelianGrowth
open WeightProof.PatternTransfer

namespace WeightProof.WitnessTransfer

variable {d : ℕ}

open Growth

private def exterior (R : Type) [CommRing R] (u : d ≤ wedgeRank d) (w : ℕ) :
    Chain (SquareGL R d) →ₗ[ℚ] Chain (SquareGL R (wedgeRank d)) :=
  push ((wedge d).gl R) - (((d : ℤ) - 2^w : ℤ) : ℚ) • push (SquareGL.pad R u)

private theorem test_push_iff {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (u : d ≤ wedgeRank d) (w : ℕ)
    {z : Chain (SquareGL R d)} {a : Chain (SquareGL R d × SquareGL R d)}
    {b : Chain (SquareGL R (wedgeRank d))}
    (hz : z ∈ Graded _ d) (ha : a ∈ Graded _ (d + 1)) (hb : b ∈ Graded _ (d + 1)) :
    Test u w (push (SquareGL.map f d) z)
      (push ((SquareGL.map f d).prodMap (SquareGL.map f d)) a)
      (push (SquareGL.map f (wedgeRank d)) b) ↔
      push (SquareGL.map f d) (bd z) = 0 ∧
      push ((SquareGL.map f d).prodMap (SquareGL.map f d))
        (bd a - reduced _ z) = 0 ∧
      push (SquareGL.map f (wedgeRank d)) (bd b - exterior R u w z) = 0 := by
  rw [Test, Witness, and_iff_right (push_graded _ hz), and_iff_right (push_graded _ ha),
    and_iff_right (push_graded _ hb), map_sub, map_sub, push_reduced, sub_eq_zero, sub_eq_zero]
  simp only [bd_push, exterior, reduced, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, map_smul, push_push, Change.representation, Change.padding]

private theorem pair_transfer {X Y : Type} [Group Y] {H : ℕ → Type} [∀ i, Group (H i)]
    {K : Type} [Group K] (q : Y →* K) (p : ∀ i, Y →* H i)
    (h : ∀ x y, q x = q y ↔ ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), p i x = p i y)
    (L : Chain X →ₗ[ℚ] Chain Y) (T : Finset (Slat X)) (S : Finset (Slat Y)) :
    ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∀ z ∈ On T, ∀ a ∈ On S,
      push q (bd a - L z) = 0 ↔ push (p i) (bd a - L z) = 0 := by
  classical
  obtain ⟨D, hD⟩ := image_on bd S
  obtain ⟨E, hE⟩ := image_on L T
  have l : On D ≤ On (D ∪ E) := Finsupp.supported_mono Finset.subset_union_left
  have r : On E ≤ On (D ∪ E) := Finsupp.supported_mono Finset.subset_union_right
  exact (eventually_push q p h (D ∪ E)).mono fun _ hi z hz a ha =>
    hi _ ((On (D ∪ E)).sub_mem (l (hD a ha)) (r (hE z hz)))

variable (F : ℕ → Type) [∀ i, Field (F i)]

local notation "φ" => Residue.φ F (hyperfilter ℕ)
local notation "π" => Pi.evalRingHom F

/-- All three equations transfer in both directions. The choice of the
indices works simultaneously for the entire spaces of input coefficients. -/
theorem eventually_test (u : d ≤ wedgeRank d) (w : ℕ)
    (T : Finset (Slat (SquareGL (∀ i, F i) d)))
    (A : Finset (Slat (SquareGL (∀ i, F i) d × SquareGL (∀ i, F i) d)))
    (B : Finset (Slat (SquareGL (∀ i, F i) (wedgeRank d)))) :
    ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∀ z ∈ On T, ∀ a ∈ On A, ∀ b ∈ On B,
      z ∈ Graded _ d → a ∈ Graded _ (d + 1) → b ∈ Graded _ (d + 1) →
      (Test u w (push (SquareGL.map φ d) z)
          (push ((SquareGL.map φ d).prodMap (SquareGL.map φ d)) a)
          (push (SquareGL.map φ (wedgeRank d)) b) ↔
        Test u w (push (SquareGL.map (π i) d) z)
          (push ((SquareGL.map (π i) d).prodMap (SquareGL.map (π i) d)) a)
          (push (SquareGL.map (π i) (wedgeRank d)) b)) := by
  let q := SquareGL.map φ d
  let p (i : ℕ) := SquareGL.map (π i) d
  have e := Residue.map_eq_iff F (hyperfilter ℕ) d
  have e₂ (x y) : (q.prodMap q) x = (q.prodMap q) y ↔
      ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ((p i).prodMap (p i)) x = ((p i).prodMap (p i)) y := by
    simp only [Prod.ext_iff, eventually_and]
    exact and_congr (e x.1 y.1) (e x.2 y.2)
  obtain ⟨D, hD⟩ := image_on bd T
  have hz := eventually_push q p e D
  have ha := pair_transfer (q.prodMap q) (fun i => (p i).prodMap (p i)) e₂ (reduced _) T A
  have hb := pair_transfer (SquareGL.map φ (wedgeRank d))
    (fun i => SquareGL.map (π i) (wedgeRank d))
    (Residue.map_eq_iff F (hyperfilter ℕ) _) (exterior _ u w) T B
  refine (hz.and (ha.and hb)).mono ?_
  rintro i ⟨iz, ia, ib⟩ z sz a sa b sb gz ga gb
  rw [test_push_iff _ _ _ gz ga gb, test_push_iff _ _ _ gz ga gb]
  exact and_congr (iz _ (hD z sz)) (and_congr (ia z sz a sa) (ib z sz b sb))

#print axioms eventually_test

end WeightProof.WitnessTransfer
