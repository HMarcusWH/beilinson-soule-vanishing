import PolarTest
import FlagCover

/-!
Extract the two diagonal representations of an upper block matrix.
This gives the exact sequence relation with arbitrary input homology.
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

def Preserves (f : G →* Single F (n+m)) : Prop :=
  ∀ a (i : Fin m) (j : Fin n), (f a).val (i.natAdd n) (j.castAdd m) = 0

variable {f : G →* Single F (n+m)}

def leftBlock (h : Preserves f) : G →* Mat F n where
  toFun a := (f a).val.submatrix (Fin.castAdd m) (Fin.castAdd m)
  map_one' := by
    ext i j
    simp [one_apply]
  map_mul' a b := by
    unfold Preserves at h
    ext i j
    simp only [map_mul,Units.val_mul,submatrix_apply,mul_apply,Fin.sum_univ_add,
      h,mul_zero,Finset.sum_const_zero,add_zero]

def rightBlock (h : Preserves f) : G →* Mat F m where
  toFun a := (f a).val.submatrix (Fin.natAdd n) (Fin.natAdd n)
  map_one' := by
    ext i j
    simp [one_apply,-Fin.natAdd_eq_addNat]
  map_mul' a b := by
    unfold Preserves at h
    ext i j
    simp only [map_mul,Units.val_mul,submatrix_apply,mul_apply,Fin.sum_univ_add,
      h,zero_mul,Finset.sum_const_zero,zero_add]

def blockFlag (n m : ℕ) (i : Fin (n+m)) : ℕ := if i.val < n then 0 else 1

theorem flag_left (m : ℕ) (i : Fin n) : blockFlag n m (i.castAdd m) = 0 :=
  ite_eq_left i.isLt

theorem flag_right (n : ℕ) (i : Fin m) : blockFlag n m (i.natAdd n) = 1 :=
  ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n i.val))

theorem preserved_upper (h : Preserves f) : Flag.Upper (blockFlag n m) f := by
  intro a i j he
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [flag_left,flag_right] at he <;> first | omega | exact h a _ _

theorem block_fwd (h : Preserves f) (d : ℕ) :
    fwd d f = fwd d (join (leftBlock h).toHomUnits (rightBlock h).toHomUnits) := by
  obtain ⟨g,hg,he⟩ := Flag.flag_fwd (preserved_upper h)
  rw [← he]
  apply congrArg (fwd d)
  refine MonoidHom.ext fun a => Units.ext ?_
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [hg,flag_left,flag_right,join_LL,join_LR,join_RL,join_RR,
      ite_true,zero_ne_one,one_ne_zero,ite_false] <;> rfl

theorem detect_blocks (hd : 0 < d) (w : ℕ) (h : Preserves f) (x : Hom G d) :
    detect w f x = detect w (leftBlock h).toHomUnits x + detect w (rightBlock h).toHomUnits x := by
  rw [← detect_join hd,detect_apply,detect_apply,symbol_apply,symbol_apply,block_fwd h]

theorem detect_conj {f g : G →* Single F n} (b : Single F n)
    (h : ∀ a, b * f a = g a * b) (w : ℕ) :
    detect (d:=d) w f = detect w g := by
  refine LinearMap.ext fun x => ?_
  rw [detect_apply,detect_apply,symbol_apply,symbol_apply,fwd_conj f g b h]

#print axioms flag_left
#print axioms flag_right
#print axioms preserved_upper
#print axioms block_fwd
#print axioms detect_blocks
#print axioms detect_conj

end WeightProof.Polar
