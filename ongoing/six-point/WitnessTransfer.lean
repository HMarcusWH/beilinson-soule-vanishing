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

variable {d r n : ℕ}

open Growth

/-- The witness rank can exceed both the input rank and the exterior rank. -/
abbrev liftWedge (R : Type) [CommRing R] (v : wedgeRank r ≤ n) :=
  (SquareGL.pad R v).comp ((wedge r).gl R)

abbrev AtRank {R : Type} [CommRing R] (d : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) (w : ℕ) :=
  Witness d (liftWedge R v) (SquareGL.pad R u) ((r : ℤ) - 2^w)

theorem lift_natural {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (v : wedgeRank r ≤ n) :
    (SquareGL.map f n).comp (liftWedge R v) = (liftWedge S v).comp (SquareGL.map f r) := by
  apply MonoidHom.ext
  intro x
  simp only [liftWedge, MonoidHom.comp_apply, SquareGL.map_pad]
  exact congrArg (SquareGL.pad S v) (DFunLike.congr_fun (Change.representation f (wedge r)) x)

private def exterior (R : Type) [CommRing R] (u : r ≤ n) (v : wedgeRank r ≤ n) (w : ℕ) :
    Chain (SquareGL R r) →ₗ[ℚ] Chain (SquareGL R n) :=
  push (liftWedge R v) - (((r : ℤ) - 2^w : ℤ) : ℚ) • push (SquareGL.pad R u)

private theorem test_push_iff {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (u : r ≤ n) (v : wedgeRank r ≤ n) (w : ℕ)
    {z : Chain (SquareGL R r)} {a : Chain (SquareGL R r × SquareGL R r)}
    {b : Chain (SquareGL R n)}
    (hz : z ∈ Graded _ d) (ha : a ∈ Graded _ (d + 1)) (hb : b ∈ Graded _ (d + 1)) :
    AtRank d u v w (push (SquareGL.map f r) z)
      (push ((SquareGL.map f r).prodMap (SquareGL.map f r)) a)
      (push (SquareGL.map f n) b) ↔
      push (SquareGL.map f r) (bd z) = 0 ∧
      push ((SquareGL.map f r).prodMap (SquareGL.map f r))
        (bd a - reduced _ z) = 0 ∧
      push (SquareGL.map f n) (bd b - exterior R u v w z) = 0 := by
  rw [AtRank, Witness, and_iff_right (push_graded _ hz), and_iff_right (push_graded _ ha),
    and_iff_right (push_graded _ hb), map_sub, map_sub, push_reduced, sub_eq_zero, sub_eq_zero]
  simp only [bd_push, exterior, reduced, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, map_smul, push_push, lift_natural, Change.padding]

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
theorem eventually_rank (d : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) (w : ℕ)
    (T : Finset (Slat (SquareGL (∀ i, F i) r)))
    (A : Finset (Slat (SquareGL (∀ i, F i) r × SquareGL (∀ i, F i) r)))
    (B : Finset (Slat (SquareGL (∀ i, F i) n))) :
    ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∀ z ∈ On T, ∀ a ∈ On A, ∀ b ∈ On B,
      z ∈ Graded _ d → a ∈ Graded _ (d + 1) → b ∈ Graded _ (d + 1) →
      (AtRank d u v w (push (SquareGL.map φ r) z)
          (push ((SquareGL.map φ r).prodMap (SquareGL.map φ r)) a)
          (push (SquareGL.map φ n) b) ↔
        AtRank d u v w (push (SquareGL.map (π i) r) z)
          (push ((SquareGL.map (π i) r).prodMap (SquareGL.map (π i) r)) a)
          (push (SquareGL.map (π i) n) b)) := by
  let q := SquareGL.map φ r
  let p (i : ℕ) := SquareGL.map (π i) r
  have e := Residue.map_eq_iff F (hyperfilter ℕ) r
  have e₂ (x y) : (q.prodMap q) x = (q.prodMap q) y ↔
      ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ((p i).prodMap (p i)) x = ((p i).prodMap (p i)) y := by
    simp only [Prod.ext_iff, eventually_and]
    exact and_congr (e x.1 y.1) (e x.2 y.2)
  obtain ⟨D, hD⟩ := image_on bd T
  have hz := eventually_push q p e D
  have ha := pair_transfer (q.prodMap q) (fun i => (p i).prodMap (p i)) e₂ (reduced _) T A
  have hb := pair_transfer (SquareGL.map φ n)
    (fun i => SquareGL.map (π i) n)
    (Residue.map_eq_iff F (hyperfilter ℕ) _) (exterior _ u v w) T B
  refine (hz.and (ha.and hb)).mono ?_
  rintro i ⟨iz, ia, ib⟩ z sz a sa b sb gz ga gb
  rw [test_push_iff _ _ _ _ gz ga gb, test_push_iff _ _ _ _ gz ga gb]
  exact and_congr (iz _ (hD z sz)) (and_congr (ia z sz a sa) (ib z sz b sb))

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
  simpa only [AtRank, liftWedge, SquareGL.pad_refl, MonoidHom.id_comp] using
    eventually_rank F d u le_rfl w T A B

#print axioms lift_natural
#print axioms eventually_rank
#print axioms eventually_test

end WeightProof.WitnessTransfer
