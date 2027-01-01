import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Matrix

/-!
The ultraproduct of a sequence of fields as a residue field of the
product ring. For fixed rank, invertibility is witnessed by finitely many
equations. This lets us lift an invertible matrix to a family invertible
at every coordinate, and compare lifts by eventual equality.
-/

noncomputable section

set_option autoImplicit false

open Filter
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace WeightProof.Residue

section Families

variable (F : ℕ → Type) [∀ i, Field (F i)] (U : Ultrafilter ℕ)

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

private theorem maximal : (vanishing F U).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨?_, ?_⟩
  · intro h
    change ∀ᶠ i in (U : Filter ℕ), (1 : F i) = 0 at h
    obtain ⟨i, hi⟩ := h.exists
    exact one_ne_zero hi
  · intro J x hJ hx hj
    have hn : ∀ᶠ i in (U : Filter ℕ), x i ≠ 0 := Ultrafilter.eventually_not.mpr hx
    let y : ∀ i, F i := fun i => (x i)⁻¹
    have e : 1 - y * x ∈ vanishing F U := by
      change ∀ᶠ i in (U : Filter ℕ), (1 - y * x) i = 0
      exact hn.mono fun i hi => sub_eq_zero.mpr (inv_mul_cancel₀ hi).symm
    simpa only [sub_add_cancel] using J.add_mem (hJ e) (J.mul_mem_left y hj)

/-- The ultraproduct field. -/
def K := (∀ i, F i) ⧸ vanishing F U

instance : Field (K F U) := by
  letI := maximal F U
  exact Ideal.Quotient.field (vanishing F U)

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
private theorem matrix_eq_iff {r : ℕ} (x y : Mat (∀ i, F i) r) :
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

private theorem matrix_ext {r : ℕ} {x y : Mat (∀ i, F i) r}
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

private theorem matrix_surjective {r : ℕ} (z : Mat (K F U) r) :
    ∃ x : Mat (∀ i, F i) r, (φ F U).mapMatrix x = z := by
  choose x hx using fun j k => surjective F U (z j k)
  exact ⟨Matrix.of x, Matrix.ext hx⟩

/-- Lift the matrix and its inverse entrywise. Outside the set where both
inverse identities hold, use the identity in that coordinate. -/
theorem map_surjective (r : ℕ) : Function.Surjective (SquareGL.map (φ F U) r) := by
  classical
  intro z
  obtain ⟨x, hx⟩ := matrix_surjective F U z.val
  obtain ⟨y, hy⟩ := matrix_surjective F U z.inv
  let A (i : ℕ) := (Pi.evalRingHom F i).mapMatrix x
  let B (i : ℕ) := (Pi.evalRingHom F i).mapMatrix y
  let good (i : ℕ) := A i * B i = 1 ∧ B i * A i = 1
  have h : ∀ᶠ i in (U : Filter ℕ), good i := by
    have h₁ := (matrix_eq_iff F U (x * y) 1).mp
      (by rw [map_mul, hx, hy, z.val_inv, map_one])
    have h₂ := (matrix_eq_iff F U (y * x) 1).mp
      (by rw [map_mul, hx, hy, z.inv_val, map_one])
    simpa only [map_mul, map_one] using h₁.and h₂
  let a (i : ℕ) : SquareGL (F i) r :=
    if e : good i then ⟨A i, B i, e.1, e.2⟩ else 1
  obtain ⟨g, hg⟩ := glue F r a
  refine ⟨g, Units.ext (Eq.trans ?_ hx)⟩
  apply (matrix_eq_iff F U g.val x).mpr
  refine h.mono fun i hi => ?_
  change (SquareGL.map (Pi.evalRingHom F i) r g).val = A i
  rw [hg]
  simp only [a, dite_eq_left hi, Units.val_mk]

end Families

/-- Maps on coordinates descend to maps on ultraproducts. -/
def map (F E : ℕ → Type) [∀ i, Field (F i)] [∀ i, Field (E i)]
    (U : Ultrafilter ℕ) (f : ∀ i, F i →+* E i) : K F U →+* K E U :=
  Ideal.Quotient.lift (vanishing F U)
    ((φ E U).comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom F i))) (by
      intro x hx
      rw [RingHom.comp_apply, ← map_zero (φ E U), eq_iff]
      change ∀ᶠ i in (U : Filter ℕ), x i = 0 at hx
      exact hx.mono fun i hi => (congrArg (f i) hi).trans (map_zero _))

theorem map_φ (F E : ℕ → Type) [∀ i, Field (F i)] [∀ i, Field (E i)]
    (U : Ultrafilter ℕ) (f : ∀ i, F i →+* E i) (x : ∀ i, F i) :
    map F E U f (φ F U x) = φ E U (fun i => f i (x i)) := rfl

#print axioms surjective
#print axioms eq_iff
#print axioms map_eq_iff
#print axioms glue
#print axioms map_surjective
#print axioms map_φ

end WeightProof.Residue
