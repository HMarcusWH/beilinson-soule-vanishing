import JetCost
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
Use an ultraproduct of commutative rings, including nilpotents. The quotient need not be a field. Matrix assembly follows Residue.lean.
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

variable (F : ℕ → Type) [∀ i, CommRing (F i)] (U : Ultrafilter ℕ)

/-- Families vanishing on a set belonging to the ultrafilter. -/
def vanishing : Ideal (∀ i, F i) where
  carrier := {x | ∀ᶠ i in (U : Filter ℕ), x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' {x y} hx hy := (Eventually.and hx hy).mono fun i h => by
    change x i + y i = 0
    rw [h.1, h.2, zero_add]
  smul_mem' c x hx := Eventually.mono hx fun i h => by
    change c i * x i = 0
    rw [h, mul_zero]

/-- The ultraproduct ring. -/
abbrev K := (∀ i, F i) ⧸ vanishing F U

/-- Projection from the product ring. -/
def φ : (∀ i, F i) →+* K F U := Ideal.Quotient.mk (vanishing F U)

theorem surjective : Function.Surjective (φ F U) :=
  Ideal.Quotient.mk_surjective

theorem eq_iff (x y : ∀ i, F i) :
    φ F U x = φ F U y ↔ ∀ᶠ i in (U : Filter ℕ), x i = y i := by
  refine Ideal.Quotient.eq.trans ?_
  change (∀ᶠ i in (U : Filter ℕ), (x - y) i = 0) ↔ _
  simp only [Pi.sub_apply, sub_eq_zero]

/-- Fixed rank is essential when taking the common set of good indices. -/
theorem matrix_eq_iff {r : ℕ} (x y : Mat (∀ i, F i) r) :
    (φ F U).mapMatrix x = (φ F U).mapMatrix y ↔
      ∀ᶠ i in (U : Filter ℕ),
        (Pi.evalRingHom F i).mapMatrix x = (Pi.evalRingHom F i).mapMatrix y := by
  simp only [← Matrix.ext_iff, RingHom.mapMatrix_apply, Matrix.map_apply,
    Pi.evalRingHom_apply, eq_iff, eventually_all]

theorem map_eq_iff (r : ℕ) (x y : SquareGL (∀ i, F i) r) :
    SquareGL.map (φ F U) r x = SquareGL.map (φ F U) r y ↔
      ∀ᶠ i in (U : Filter ℕ),
        SquareGL.map (Pi.evalRingHom F i) r x = SquareGL.map (Pi.evalRingHom F i) r y := by
  simp only [Units.ext_iff]
  exact matrix_eq_iff F U x.val y.val

theorem matrix_ext {r : ℕ} {x y : Mat (∀ i, F i) r}
    (h : ∀ i, (Pi.evalRingHom F i).mapMatrix x = (Pi.evalRingHom F i).mapMatrix y) :
    x = y :=
  Matrix.ext fun j k => funext fun i => Matrix.ext_iff.mpr (h i) j k

/-- Assemble the values and the inverses separately, then check both
inverse laws pointwise. -/
theorem glue (r : ℕ) (a : ∀ i, SquareGL (F i) r) :
    ∃ g : SquareGL (∀ i, F i) r, ∀ i, SquareGL.map (Pi.evalRingHom F i) r g = a i := by
  let x : Mat (∀ i, F i) r := Matrix.of fun j k i => (a i).val j k
  let y : Mat (∀ i, F i) r := Matrix.of fun j k i => (a i).inv j k
  refine ⟨⟨x, y, matrix_ext F fun i => ?_, matrix_ext F fun i => ?_⟩,
    fun i => Units.ext rfl⟩
  · rw [map_mul, map_one]
    exact (a i).val_inv
  · rw [map_mul, map_one]
    exact (a i).inv_val

variable {S : Type} [CommRing S]

theorem map_comp {R T : Type} [CommRing R] [CommRing T] (f : R →+* S) (g : S →+* T)
    (n : ℕ) : (SquareGL.map g n).comp (SquareGL.map f n) =
    SquareGL.map (g.comp f) n := by
  ext
  rfl

theorem push_comp {R T : Type} [CommRing R] [CommRing T] (f : R →+* S) (g : S →+* T)
    (z : Chain (SquareGL R n)) : push (SquareGL.map g n) (push (SquareGL.map f n) z) =
    push (SquareGL.map (g.comp f) n) z := by
  rw [push_push, map_comp]

theorem reduce_cost {G H : Type} [Group G] [Group H] (f : G →* H) {v : Chain G}
    (hv : Filled d m v) : Filled d m (push f v) := by
  obtain ⟨b,hb,he,hc⟩ := hv
  exact ⟨push f b,push_graded _ hb,(bd_push _ _).trans (congrArg _ he),
    (push_cost _ _).trans hc⟩

abbrev diagonal (f : ∀ i, S →+* F i) : S →+* K F UF :=
  (φ F UF).comp (RingHom.pi f)

theorem product_cost (f : ∀ i, S →+* F i) (z : Chain (SquareGL S n))
    (h : ∀ᶠ i in 𝓤, Filled d m (push (SquareGL.map (f i) n) z)) :
    Filled d m (push (SquareGL.map (diagonal F f) n) z) := by
  unfold diagonal
  rw [← push_comp]
  apply cost_in_limit (SquareGL.map (φ F UF) n)
    (fun i => SquareGL.map (Pi.evalRingHom F i) n) (map_eq_iff F UF n) (glue F n)
  refine h.mono fun i hi => ?_
  rw [push_comp]
  exact hi

#print axioms surjective
#print axioms eq_iff
#print axioms matrix_eq_iff
#print axioms map_eq_iff
#print axioms matrix_ext
#print axioms glue
#print axioms map_comp
#print axioms push_comp
#print axioms reduce_cost
#print axioms product_cost

end WeightProof.Jets
