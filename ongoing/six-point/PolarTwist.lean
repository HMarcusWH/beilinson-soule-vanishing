import PolarMinimal
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
In weights greater than one the derivation is invariant under twisting
by an arbitrary scalar character.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


open Matrix

def line (χ : G →* Fˣ) : G →* Single F 1 := (GeneralLinearGroup.scalar (Fin 1)).comp χ

def twist (χ : G →* Fˣ) (f : G →* Single F n) : G →* Single F n where
  toFun a := GeneralLinearGroup.scalar (Fin n) (χ a) * f a
  map_one' := by rw [map_one,map_one,map_one,one_mul]
  map_mul' a b := by
    rw [map_mul,map_mul,map_mul,mul_assoc,← mul_assoc (GeneralLinearGroup.scalar _ (χ b)),
      GeneralLinearGroup.scalar_commute (χ b) (f a)]
    simp only [mul_assoc]

theorem twist_entry (χ : G →* Fˣ) (f : G →* Single F n) (a : G) (i j : Fin n) :
    (twist χ f a).val i j = (χ a).val * (f a).val i j := by
  change (Matrix.scalar (Fin n) (χ a).val * (f a).val) i j = _
  rw [scalar_apply,diagonal_mul]

theorem line_entry (χ : G →* Fˣ) (a : G) (i j : Fin 1) :
    (line χ a).val i j = (χ a).val := by
  change Matrix.scalar (Fin 1) (χ a).val i j = _
  rw [scalar_apply,Subsingleton.elim i j,diagonal_apply_eq]

theorem twist_perm (χ : G →* Fˣ) (f : G →* Single F n) :
    Permuted (tens f (line χ)) (twist χ f) := by
  refine ⟨finProdFinEquiv.symm.trans (Equiv.prodUnique _ _),?_⟩
  intro a i j
  obtain ⟨i,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finProdFinEquiv.surjective j
  simp only [tens_entry,Equiv.trans_apply,Equiv.symm_apply_apply,twist_entry,line_entry]
  exact mul_comm _ _

theorem twist_det (χ : G →* Fˣ) (f : G →* Single F n) (a : G) :
    GeneralLinearGroup.det (twist χ f a) =
      χ a ^ n * GeneralLinearGroup.det (f a) := by
  change GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) (χ a) * f a) = _
  rw [map_mul,GeneralLinearGroup.det_scalar,Fintype.card_fin]

theorem detect_twist {w : ℕ} (hd : 0 < d) (hw : 1 < w) (hs : NoSplit F d w)
    (χ : G →* Fˣ) (f : G →* Single F n) (x : Hom G d) :
    detect w (twist χ f) x = detect w f x := by
  rw [← detect_perm (twist_perm χ f),detect_tens hd hs,low_rank hd hs hw,
    smul_zero,zero_add,Nat.cast_one,one_smul]

def Special (f : G →* Single F n) := ∀ a, GeneralLinearGroup.det (f a) = 1

theorem special_comp {f : G →* Single F n} (h : Special f) (g : H →* G) :
    Special (f.comp g) := fun a => h (g a)

#print axioms twist_entry
#print axioms line_entry
#print axioms twist_perm
#print axioms twist_det
#print axioms detect_twist
#print axioms special_comp

end WeightProof.Polar
