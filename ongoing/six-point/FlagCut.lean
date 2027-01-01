import ShearRing
import TorusEntries

/-! Splitting a preserved block flag at a single integer threshold. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable

namespace WeightProof.Flag

variable {G H I J P Q : Type} {d p q : ℕ}

open WeightProof.Shear WeightProof.Modular WeightProof.Torus

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}

variable {w : Fin r → ℕ} {f : G →* SquareGL F r} {k : ℕ}

def Upper (w : Fin r → ℕ) (f : G →* SquareGL F r) : Prop :=
  ∀ a i j, w j < w i → (f a).val i j = 0

def cut (F : Type) [Field F] (w : Fin r → ℕ) (k : ℕ) : Mat F r :=
  Matrix.diagonal fun i => if w i < k then 1 else 0

theorem cut_left (w : Fin r → ℕ) (k : ℕ) (x : Mat F r) (i j : Fin r) :
    (cut F w k * x) i j = if w i < k then x i j else 0 := by
  simp [cut,Matrix.diagonal_mul,ite_mul]

theorem cut_right (w : Fin r → ℕ) (k : ℕ) (x : Mat F r) (i j : Fin r) :
    (x * cut F w k) i j = if w j < k then x i j else 0 := by
  simp [cut,Matrix.mul_diagonal,mul_ite]

theorem cut_sq (F : Type) [Field F] (w : Fin r → ℕ) (k : ℕ) :
    cut F w k * cut F w k = cut F w k := by
  ext i j
  rw [cut_left]
  by_cases h : i = j
  · subst j
    simp [cut]
  · simp [cut,h]

theorem cut_part (w : Fin r → ℕ) (k : ℕ) (x : Mat F r) (i j : Fin r) :
    part (cut F w k) x i j =
      (if w i < k then x i j else 0) - (if w j < k then x i j else 0) := by
  rw [part,Matrix.sub_apply,cut_left,cut_right]

theorem cut_preserves (h : Upper w f) (k : ℕ) : Preserves (cut F w k) f := by
  intro a
  constructor
  · ext i j
    rw [cut_left,cut_part]
    split_ifs with h1 h2 h3 <;> try rfl
    · rw [h a i j (by omega),sub_zero]
    · rw [sub_zero]
  · ext i j
    rw [cut_right,cut_part,Matrix.zero_apply]
    split_ifs with h1 h2 <;> try rfl
    · rw [sub_self]
    · rw [h a i j (by omega),sub_zero]

theorem erased (h : Upper w f) (k : ℕ) (a : G) (i j : Fin r) :
    (eraseRep (cut_preserves h k) a).val i j =
      if w i < k ∧ k ≤ w j then 0 else (f a).val i j := by
  rw [erase_val,erase,Matrix.sub_apply,cut_part]
  by_cases hi : w i < k
  · by_cases hj : w j < k
    · simp [hi,hj,not_le.mpr hj]
    · simp [hi,hj,le_of_not_gt hj]
  · by_cases hj : w j < k
    · simp [hi,hj,h a i j (by omega)]
    · simp [hi,hj]

theorem erased_upper (h : Upper w f) (k : ℕ) : Upper w (eraseRep (cut_preserves h k)) := by
  intro a i j hji
  rw [erased h,h _ _ _ hji,ite_self]

#print axioms cut_left
#print axioms cut_right
#print axioms cut_sq
#print axioms cut_part
#print axioms cut_preserves
#print axioms erased
#print axioms erased_upper

end WeightProof.Flag
