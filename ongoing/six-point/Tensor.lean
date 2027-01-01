import WeightProof.Fields

/-!
# An exterior-square witness for stable Adams weights

This file uses the vendored RegImage chain model and WeightProof over an
arbitrary field. It separates the unconditional statement after padding
from the statement at a fixed rank, where stability is an explicit input.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open PolyRep Stable

namespace WeightProof.ExteriorWitness

variable {F : Type} [Field F] {d r : ℕ}

/-- On primitive classes the tensor square acts by twice the rank. -/
theorem tensor_primitive (x : Stage F d r) :
    test (tensor r) x = (2 * (r : ℚ)) • ι r x := by
  obtain ⟨E, hE⟩ := Modular.over_field x
  rw [tensor, ← hE, char_prod, hE.leib, hE, test_std, two_mul, add_smul]

/-- A weight w+1 test, with subtraction in ℚ even in small characteristic. -/
theorem eigen_iff (w : ℕ) (x : Stage F d r) :
    Integral.psi F d (ι r x) = (2 : ℚ) ^ (w+1) • ι r x ↔
      test (wedge r) x = ((r : ℚ) - 2^w) • ι r x := by
  rw [Integral.psi_ι, square, LinearMap.sub_apply, LinearMap.smul_apply,
    tensor_primitive, mul_smul, pow_succ', mul_smul, ← smul_sub,
    smul_right_inj (by decide : (2 : ℚ) ≠ 0), sub_smul]
  rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm, eq_comm]

/-- At the common rank h, subtract the specified multiple of the inclusion. -/
def defect {h : ℕ} (u : r ≤ h) (v : wedgeRank r ≤ h)
    (w : ℕ) (z : Primitive (SquareGL F r) d) : Primitive (SquareGL F h) d :=
  pushPrimitive d (SquareGL.pad F v) (pushPrimitive d ((wedge r).gl F) z) -
    ((r : ℚ) - 2^w) • pushPrimitive d (SquareGL.pad F u) z

theorem stable_defect {h : ℕ} (u : r ≤ h) (v : wedgeRank r ≤ h)
    (w : ℕ) (z : Primitive (SquareGL F r) d) :
    ι h (pcl d (defect u v w z)) = 0 ↔
      Integral.psi F d (ι r (pcl d z)) = (2 : ℚ) ^ (w+1) • ι r (pcl d z) := by
  rw [eigen_iff, defect, map_sub, map_smul, map_sub, map_smul,
    ← pfwd_pcl, ← pfwd_pcl, ← pfwd_pcl, compat, compat, sub_eq_zero]
  rfl

/-- This conclusion needs no homology stability hypothesis. -/
theorem padded_iff {h : ℕ} (u : r ≤ h) (v : wedgeRank r ≤ h)
    (w : ℕ) (z : Primitive (SquareGL F r) d) :
    Certificates.FitsAfterPadding (operations F) (defect u v w z) ↔
      Integral.psi F d (ι r (pcl d z)) = (2 : ℚ) ^ (w+1) • ι r (pcl d z) :=
  (Certificates.fits_iff (Integral.object F d) (defect u v w z)).trans
    (stable_defect u v w z)

/-- At the exterior rank, an ordinary boundary detects the weight if
stabilization is injective there. The hypothesis only concerns primitives. -/
theorem fixed_iff (u : r ≤ wedgeRank r)
    (hinj : Function.Injective (ι (wedgeRank r) : Stage F d (wedgeRank r) →ₗ[ℚ] K F d))
    (w : ℕ) (z : Primitive (SquareGL F r) d) :
    (∃ b, b ∈ Graded (SquareGL F (wedgeRank r)) (d+1) ∧
      bd b = push ((wedge r).gl F) z.val -
        ((r : ℚ) - 2^w) • push (SquareGL.pad F u) z.val) ↔
      Integral.psi F d (ι r (pcl d z)) = (2 : ℚ) ^ (w+1) • ι r (pcl d z) := by
  rw [← stable_defect u le_rfl, map_eq_zero_iff _ hinj, pcl_zero, defect, SquareGL.pad_refl]
  change _ ↔ push (.id _) (push ((wedge r).gl F) z.val) -
    ((r : ℚ) - 2^w) • push (SquareGL.pad F u) z.val ∈ Boundary _ _
  rw [push_id]
  rfl

/-- For any field, degree and positive weight it is enough to test just the
exterior defect after padding. The maximum rank is taken before the padding. -/
theorem vanishes_iff (F : Type) [Field F] (d w : ℕ) :
    Vanishes F (w+1) d ↔
      ∀ r, d ≤ r → ∀ z : Primitive (SquareGL F r) d,
        Certificates.FitsAfterPadding (operations F)
          (defect (le_max_left r (wedgeRank r)) (le_max_right r (wedgeRank r)) w z) →
        Certificates.FitsAfterPadding (operations F) z := by
  constructor
  · intro h r _ z hz
    have e := (padded_iff _ _ _ _).mp hz
    apply (Certificates.fits_iff (Integral.object F d) z).mpr
    exact (Submodule.eq_bot_iff _).mp h (ι r (pcl d z)) (sub_eq_zero.mpr e)
  · intro h
    apply (Submodule.eq_bot_iff _).mpr
    change ∀ ⦃x : K F d⦄, Integral.psi F d x - (2 : ℚ) ^ (w+1) • x = 0 → x = 0
    intro x hx
    obtain ⟨r, hr, y, rfl⟩ := Stable.cover d x
    obtain ⟨z, rfl⟩ := pcl_surj d y
    exact (Certificates.fits_iff (Integral.object F d) z).mp
      (h r hr z ((padded_iff _ _ _ _).mpr (sub_eq_zero.mp hx)))

/-- If primitive stabilization is bijective at r and injective at the
exterior rank, both boundaries may be checked without further padding. -/
theorem fixed_vanishes_iff (u : r ≤ wedgeRank r)
    (hbij : Function.Bijective (ι r : Stage F d r →ₗ[ℚ] K F d))
    (hinj : Function.Injective (ι (wedgeRank r) : Stage F d (wedgeRank r) →ₗ[ℚ] K F d))
    (w : ℕ) :
    Vanishes F (w+1) d ↔
      ∀ z : Primitive (SquareGL F r) d,
        (∃ b, b ∈ Graded (SquareGL F (wedgeRank r)) (d+1) ∧
          bd b = push ((wedge r).gl F) z.val -
            ((r : ℚ) - 2^w) • push (SquareGL.pad F u) z.val) →
        ∃ y, y ∈ Graded (SquareGL F r) (d+1) ∧ bd y = z.val := by
  constructor
  · intro h z hz
    have e := (fixed_iff u hinj w z).mp hz
    have hzero : ι r (pcl d z) = 0 :=
      (Submodule.eq_bot_iff _).mp h (ι r (pcl d z)) (sub_eq_zero.mpr e)
    exact (pcl_zero d z).mp ((map_eq_zero_iff _ hbij.1).mp hzero)
  · intro h
    apply (Submodule.eq_bot_iff _).mpr
    change ∀ ⦃x : K F d⦄, Integral.psi F d x - (2 : ℚ) ^ (w+1) • x = 0 → x = 0
    intro x hx
    obtain ⟨y, rfl⟩ := hbij.2 x
    obtain ⟨z, rfl⟩ := pcl_surj d y
    have hzero := (pcl_zero d z).mpr (h z ((fixed_iff u hinj w z).mpr (sub_eq_zero.mp hx)))
    rw [hzero, map_zero]

/-- Every remaining weight in the original stable primitive statement,
with no hypothesis of homology stability and no tensor-square witness. -/
theorem all_fields_iff :
    BeilinsonSoule ↔
      ∀ (F : Type) [Field F] (w d : ℕ), 0 < w → 2*(w+1) ≤ d →
        ∀ r, d ≤ r → ∀ z : Primitive (SquareGL F r) d,
          Certificates.FitsAfterPadding (operations F)
            (defect (le_max_left r (wedgeRank r)) (le_max_right r (wedgeRank r)) w z) →
          Certificates.FitsAfterPadding (operations F) z := by
  rw [weights_ge_two_iff]
  constructor
  · intro h F _ w d hw hd
    exact (vanishes_iff F d w).mp (h F (w+1) d (by omega) hd)
  · intro h F _ q d hq hd
    cases q with
    | zero => omega
    | succ w => exact (vanishes_iff F d w).mpr (h F w d (by omega) hd)

end WeightProof.ExteriorWitness

#print axioms WeightProof.ExteriorWitness.tensor_primitive
#print axioms WeightProof.ExteriorWitness.eigen_iff
#print axioms WeightProof.ExteriorWitness.stable_defect
#print axioms WeightProof.ExteriorWitness.padded_iff
#print axioms WeightProof.ExteriorWitness.fixed_iff
#print axioms WeightProof.ExteriorWitness.vanishes_iff
#print axioms WeightProof.ExteriorWitness.fixed_vanishes_iff
#print axioms WeightProof.ExteriorWitness.all_fields_iff
