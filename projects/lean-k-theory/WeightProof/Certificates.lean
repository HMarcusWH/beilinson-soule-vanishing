module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Stable.Model

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof.Certificates

/-!
Adams eigenspace vanishing as an implication between two ordinary
finite-chain fillings. No restriction on the rank of the filling
or the number of terms is imposed.
-/

variable {R : Type} [CommRing R] {d r : ℕ}

def FitsAfterPadding (P : Operations R) (z : Primitive (SquareGL R r) d) : Prop :=
  ∃ (s : ℕ) (h : r ≤ s) (w : Chain (SquareGL R s)),
    w ∈ Graded (SquareGL R s) (d+1) ∧ bd w = push (P.pad h) z.val

abbrev size (r : ℕ) := max r (max (r*r) (wedgeRank r))

def enlarge (P : Operations R) {s : ℕ} (h : r ≤ s) :
    Primitive (SquareGL R r) d →ₗ[ℚ] Primitive (SquareGL R s) d :=
  pushPrimitive d (P.pad h)

def defect (P : Operations R) (q : ℕ) (z : Primitive (SquareGL R r) d) :
    Primitive (SquareGL R (size r)) d :=
  enlarge P ((le_max_left _ _).trans (le_max_right _ _)) (pushPrimitive d (P.tensor r) z) -
  (2:ℚ) • enlarge P ((le_max_right _ _).trans (le_max_right _ _))
    (pushPrimitive d (P.wedge r) z) -
  (2:ℚ)^q • enlarge P (le_max_left _ _) z

def Test (P : Operations R) (d q lower : ℕ) : Prop :=
  ∀ r, lower ≤ r → ∀ z : Primitive (SquareGL R r) d,
    FitsAfterPadding P (defect P q z) → FitsAfterPadding P z

variable (M : RationalK R d)

theorem fits_iff (z : Primitive (SquareGL R r) d) :
    FitsAfterPadding M.toOperations z ↔ M.cls r z = 0 := by
  rw [M.kernel]
  rfl

theorem pad {s : ℕ} (h : r ≤ s) (z : Primitive (SquareGL R r) d) :
    M.cls s (enlarge M.toOperations h z) = M.cls r z := by
  obtain ⟨_, e⟩ := M.cls_pad h z
  exact e

theorem cls_defect (q : ℕ) (z : Primitive (SquareGL R r) d) :
    M.cls (size r) (defect M.toOperations q z) =
      M.ψ (M.cls r z) - (2:ℚ)^q • M.cls r z := by
  obtain ⟨_, _, e⟩ := M.ψ_cls z
  rw [defect, map_sub, map_sub, map_smul, map_smul, pad, pad, pad, e]
  rfl

theorem eigen_iff (q : ℕ) (z : Primitive (SquareGL R r) d) :
    FitsAfterPadding M.toOperations (defect M.toOperations q z) ↔
      M.cls r z ∈ M.motivic q := by
  rw [fits_iff, cls_defect]
  rfl

theorem test_iff (q lower : ℕ) :
    Test M.toOperations d q lower ↔ M.motivic q = ⊥ := by
  constructor
  · intro test
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨r, hr, z, rfl⟩ := M.cover lower x
    exact (fits_iff M z).mp (test r hr z ((eigen_iff M q z).mpr hx))
  · intro e r _ z hz
    have h := (eigen_iff M q z).mp hz
    rw [e] at h
    exact (fits_iff M z).mpr h

/-- Chain-only version across all fields. Both sides of the implication
are existential assertions about finite rational sums of matrices. -/
def ChainVanishing : Prop :=
  ∀ (F : Type) [Field F] (q d : ℕ), 0 < q → 2*q ≤ d →
    Test (PolyRep.operations F) d q d

theorem chain_iff (R : Type) [CommRing R] [Algebra ℚ R] (q d : ℕ) :
    Test (PolyRep.operations R) d q d ↔ (Stable.object R d).motivic q = ⊥ :=
  test_iff (Stable.object R d) q d

end WeightProof.Certificates
