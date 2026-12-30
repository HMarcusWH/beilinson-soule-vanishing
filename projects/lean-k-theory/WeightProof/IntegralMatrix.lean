module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.PolyRep
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Basis
import OAI.NumberTheory.BirchSwinnertonDyer.Nesbitt

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace WeightProof.Modular

/-!
Rational and integral intertwiners.
The semisimplicity and rational conjugation arguments below are adapted
from OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.PolyRep
at 0364b3e06d1c3b91010358658966a9ae79491f15 (Apache 2.0).
We retain the single rational matrix acting on the full matrix monoid.
-/

open Matrix

variable {n m : ℕ}

section

open _root_.Representation OAI.NumberTheory.BirchSwinnertonDyer.Representation

private def rep (ρ : PolyRep n m) : Representation ℚ (Mat ℚ n) (Fin m → ℚ) :=
  toLinAlgEquiv'.toAlgHom.toMonoidHom.comp ρ.run

private theorem ss (ρ : PolyRep n m) : IsSemisimpleRepresentation (rep ρ) := by
  let B : LinearMap.BilinForm ℚ (Fin m → ℚ) := dotProductBilin ℚ ℚ
  have hB : B.IsRefl := fun x y h => (dotProduct_comm y x).trans h
  refine ⟨fun V => ?_⟩
  let W : Subrepresentation (rep ρ) :=
    { toSubmodule := B.orthogonal V.toSubmodule
      apply_mem_toSubmodule := fun g x hx y hy => by
        change y ⬝ᵥ ρ.run g *ᵥ x = 0
        rw [dotProduct_mulVec, ← mulVec_transpose, ← ρ.transpose]
        exact hx _ (V.apply_mem_toSubmodule gᵀ hy) }
  have h : IsCompl V.toSubmodule W.toSubmodule :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hB).mpr
      (Submodule.disjoint_def.mpr fun x hv hw => dotProduct_self_eq_zero.mp (hw x hv))
  exact ⟨W, fun _ v w => h.disjoint v w, fun _ v w => h.codisjoint v w⟩

variable {ρ σ : PolyRep n m}

theorem intertwines (e : ρ.char = σ.char) :
    ∃ b : SquareGL ℚ m, ∀ g, b.val * ρ.run g = σ.run g * b.val := by
  have := ss ρ
  have := ss σ
  obtain ⟨u⟩ : Nonempty ((rep ρ).Equiv (rep σ)) := equiv_of_trace_eq fun g =>
    (trace_toLin'_eq _).trans ((congrFun e g).trans (trace_toLin'_eq _).symm)
  let w : (Module.End ℚ (Fin m → ℚ))ˣ :=
    ⟨u.toLinearMap, u.toLinearEquiv.symm.toLinearMap, LinearMap.ext (u.right_inv),
      LinearMap.ext (u.left_inv)⟩
  refine ⟨Units.map toLinAlgEquiv'.symm.toAlgHom.toMonoidHom w, fun g => ?_⟩
  change toLinAlgEquiv'.symm w.val * _ = _ * toLinAlgEquiv'.symm w.val
  apply toLinAlgEquiv'.injective
  rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
  exact u.isIntertwining' g

end

variable {ρ σ : PolyRep n m}

theorem clear_matrix (A : Mat ℚ m) :
    ∃ (B : Mat ℤ m) (r : ℚ), r ≠ 0 ∧ B.map (Int.castRingHom ℚ) = r • A := by
  let factor := fun u : Fin m × Fin m => (A u.1 u.2).den
  let D := ∏ u, factor u
  have hd : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _
  have aux (i j : Fin m) : ∃ a : ℤ, (a : ℚ) = (D : ℚ) * A i j := by
    obtain ⟨k,hk⟩ : (A i j).den ∣ D :=
      Finset.dvd_prod_of_mem factor (Finset.mem_univ (i,j))
    refine ⟨(A i j).num * (k : ℤ),?_⟩
    rw [hk,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← Rat.mul_den_eq_num]
    rw [mul_assoc,mul_comm (A i j)]
  choose B hB using aux
  exact ⟨Matrix.of B,(D:ℚ),by exact_mod_cast hd, by ext i j; exact hB i j⟩

theorem clear_injective (A : SquareGL ℚ m) (B : Mat ℤ m) (r : ℚ) (hr : r ≠ 0)
    (h : B.map (Int.castRingHom ℚ) = r • A.val) :
    Function.Injective (Matrix.mulVecLin B) := by
  let φ := Int.castRingHom ℚ
  intro x y heq
  have t : B *ᵥ x = B *ᵥ y := heq
  have e : B.map φ *ᵥ (φ ∘ x) = B.map φ *ᵥ (φ ∘ y) := by
    funext j
    rw [← RingHom.map_mulVec,← RingHom.map_mulVec,t]
  dsimp only [φ] at e
  rw [h,smul_mulVec,smul_mulVec] at e
  have eq := Matrix.mulVec_injective_of_isUnit A.isUnit (smul_right_injective _ hr e)
  funext i
  exact Int.cast_injective (α:=ℚ) (congrFun eq i)

theorem integer_intertwiner (e : ρ.char = σ.char) :
    ∃ B : Mat ℤ m, Function.Injective (Matrix.mulVecLin B) ∧
      ∀ X : Mat ℤ n, B * ρ.run X = σ.run X * B := by
  obtain ⟨A,hA⟩ := intertwines e
  obtain ⟨B,r,hr,hB⟩ := clear_matrix A.val
  refine ⟨B,clear_injective A B r hr hB,fun X => ?_⟩
  let φ := Int.castRingHom ℚ
  have hm : (B * ρ.run X).map φ = (σ.run X * B).map φ := by
    rw [Matrix.map_mul,Matrix.map_mul,← ρ.natural,← σ.natural]
    dsimp only [φ]
    rw [hB,Matrix.smul_mul,Matrix.mul_smul,hA]
  ext i j
  exact Int.cast_injective (α:=ℚ) (congrArg (fun M => M i j) hm)

open MvPolynomial in
theorem universal {B : Mat ℤ m}
    (h : ∀ X : Mat ℤ n, B * ρ.run X = σ.run X * B)
    {R : Type} [CommRing R] (X : Mat R n) :
    B.map (Int.castRingHom R) * ρ.run X = σ.run X * B.map (Int.castRingHom R) := by
  let Y : Mat (MvPolynomial (Fin n × Fin n) ℤ) n :=
    Matrix.of fun i j => MvPolynomial.X (i, j)
  let A := B.map (C (σ := Fin n × Fin n))
  have g : A * ρ.run Y = σ.run Y * A := by
    ext i j : 1
    refine MvPolynomial.funext fun z => ?_
    have hA : A.map (eval z) = B := by ext; simp [A]
    suffices (A * ρ.run Y).map (eval z) = (σ.run Y * A).map (eval z) from
      congrArg (fun t => t i j) this
    rw [Matrix.map_mul,Matrix.map_mul,hA,← ρ.natural,← σ.natural,h]
  let φ := eval₂Hom (Int.castRingHom R) (fun p : Fin n × Fin n => X p.1 p.2)
  have hA : A.map φ = B.map (Int.castRingHom R) := by
    ext i j
    exact eval₂Hom_C _ _ _
  have hY : Y.map φ = X := by ext; simp [Y,φ]
  have he : (A * ρ.run Y).map φ = _ := congrArg (Matrix.map · φ) g
  rw [Matrix.map_mul,Matrix.map_mul,hA,← ρ.natural,← σ.natural,hY] at he
  exact he

end WeightProof.Modular
