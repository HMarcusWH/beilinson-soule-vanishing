import FlagCut
import ShearBlock

/-! On rational group homology a block upper triangular representation
has the same effect as the sum of its diagonal blocks. -/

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

def Clean (w : Fin r → ℕ) (k : ℕ) (f : G →* SquareGL F r) : Prop :=
  ∀ a i j, w i < w j → w i < k → (f a).val i j = 0

theorem clean_next (h : Upper w f) (hc : Clean w k f) :
    Clean w (k+1) (eraseRep (cut_preserves h (k+1))) := by
  intro a i j hij hi
  rw [erased h]
  split
  · rfl
  · exact hc _ _ _ hij (by omega)

theorem clean_flag (h : Upper w f) (k : ℕ) :
    ∃ g : G →* SquareGL F r, Upper w g ∧ Clean w k g ∧
      (∀ a i j, w i = w j → (g a).val i j = (f a).val i j) ∧
      ∀ d, fwd d g = fwd d f := by
  induction k with
  | zero =>
    exact ⟨f,h,fun _ _ _ _ hi => False.elim (Nat.not_lt_zero _ hi),
      fun _ _ _ _ => rfl,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨g,hg,hc,he,hf⟩ := ih
    refine ⟨_,erased_upper hg (k+1),clean_next hg hc,?_,?_⟩
    · intro a i j hij
      rw [erased hg,ite_eq_right (by omega : ¬ (w i < k+1 ∧ k+1 ≤ w j))]
      exact he _ _ _ hij
    intro d
    exact (block_fwd F (cut_sq F w (k+1)) (cut_preserves hg (k+1)) d).trans (hf d)

theorem flag_fwd (h : Upper w f) :
    ∃ g : G →* SquareGL F r, (∀ a i j, (g a).val i j =
      if w i = w j then (f a).val i j else 0) ∧ ∀ d, fwd d g = fwd d f := by
  obtain ⟨g,hg,hc,he,hf⟩ := clean_flag h (Finset.univ.sup w + 1)
  refine ⟨g,?_,hf⟩
  intro a i j
  split
  · exact he a i j (by assumption)
  · rcases lt_or_gt_of_ne (show w i ≠ w j by assumption) with hij|hji
    · exact hc _ _ _ hij (Nat.lt_succ_of_le (Finset.le_sup (f := w) (Finset.mem_univ _)))
    · exact hg _ _ _ hji

theorem triangular_fwd (h : Upper Fin.val f) :
    ∃ g : G →* SquareGL F r, (∀ a, OnAxis (g a)) ∧ ∀ d, fwd d g = fwd d f := by
  obtain ⟨g,hg,hf⟩ := flag_fwd h
  refine ⟨g,?_,hf⟩
  intro a i j hne
  rw [hg,ite_eq_right (fun h => hne (Fin.ext h))]

#print axioms clean_next
#print axioms clean_flag
#print axioms flag_fwd
#print axioms triangular_fwd

end WeightProof.Flag
