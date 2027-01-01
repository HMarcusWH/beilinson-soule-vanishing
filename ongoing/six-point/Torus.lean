import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Matrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
A one-parameter subgroup acting by a common scalar on a nonempty
coordinate subspace and by the identity on the complementary coordinates.
Its determinant is a power map with at most as many roots of unity as
the dimension of that subspace, even in positive characteristic.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace WeightProof.Torus

private def factors (F : Type) [Field F] {n : ℕ} (T : Finset (Fin n)) :
    F →* (Fin n → F) where
  toFun x i := if i ∈ T then x else 1
  map_one' := by ext; simp
  map_mul' x y := by ext i; simp only [Pi.mul_apply]; split <;> simp

/-- Scale all coordinates in T by the parameter. -/
def line (F : Type) [Field F] {n : ℕ} (T : Finset (Fin n)) : Fˣ →* SquareGL F n :=
  Units.map ((Matrix.diagonalRingHom (Fin n) F).toMonoidHom.comp (factors F T))

/-- Determinant valued in the group of nonzero scalars. -/
def det (F : Type) [Field F] (n : ℕ) : SquareGL F n →* Fˣ :=
  Units.map Matrix.detMonoidHom

variable {F : Type} [Field F] {n : ℕ}

theorem entry (T : Finset (Fin n)) (x : Fˣ) (i j : Fin n) :
    (line F T x).val i j = if i = j then (if i ∈ T then (x : F) else 1) else 0 := by
  change Matrix.diagonal (fun k => if k ∈ T then (x : F) else 1) i j = _
  rw [Matrix.diagonal_apply]

theorem det_line (T : Finset (Fin n)) (x : Fˣ) : det F n (line F T x) = x ^ T.card := by
  apply Units.ext
  change Matrix.det (Matrix.diagonal (fun i => if i ∈ T then (x : F) else 1)) = _
  rw [Matrix.det_diagonal, ← Finset.prod_filter, Units.val_pow_eq_pow_val, Finset.prod_const]
  simp

/-- The diagonal map is injective, and its determinant over an algebraically
closed field is surjective with uniformly bounded finite kernel. -/
theorem properties (F : Type) [Field F] [IsAlgClosed F] {n : ℕ}
    (T : Finset (Fin n)) (ht : T.Nonempty) :
    Function.Injective (line F T) ∧ Function.Surjective ((det F n).comp (line F T)) ∧
    ∃ _ : Fintype (((det F n).comp (line F T)).ker),
      Fintype.card (((det F n).comp (line F T)).ker) ≤ n := by
  have hp := Finset.card_pos.mpr ht
  refine ⟨?_, ?_, ?_⟩
  · intro x y he
    obtain ⟨i, hi⟩ := ht
    have h := congrArg (fun M : SquareGL F n => M.val i i) he
    apply Units.ext
    simpa only [entry, hi, ite_true] using h
  · intro y
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (y : F) hp
    have hn : x ≠ 0 := by
      intro h
      rw [h, zero_pow hp.ne'] at hx
      exact y.ne_zero hx.symm
    refine ⟨Units.mk0 x hn, ?_⟩
    rw [MonoidHom.comp_apply, det_line]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hx)
  · have hk : ((det F n).comp (line F T)).ker = rootsOfUnity T.card F := by
      ext x
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, det_line, mem_rootsOfUnity]
    rw [hk]
    let _ : NeZero T.card := ⟨hp.ne'⟩
    let _ := Fintype.ofFinite (rootsOfUnity T.card F)
    refine ⟨inferInstance, ?_⟩
    rw [← Nat.card_eq_fintype_card]
    exact (card_rootsOfUnity F T.card).trans (Finset.card_le_univ T |>.trans (Fintype.card_fin n).le)

#print axioms entry
#print axioms det_line
#print axioms properties

end WeightProof.Torus
