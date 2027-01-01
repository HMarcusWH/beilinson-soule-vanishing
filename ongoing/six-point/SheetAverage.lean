import SheetPairs

/-!
Averaging a translated diagonal gives two independent sheet indices. Splitting the difference then leaves only the two axes.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Copies

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases




open WeightProof.ConfigK

open WeightProof.Horn
variable {S : Type} [Group S] [Fintype S]


variable {a : Fin (d+2) → S} {t : Fin (d+2) → G} {x y : S → Fin (d+2) → G}

variable (l : Chain (G × G) →ₗ[ℚ] V) (hl : Boundary (G × G) (d+1) ≤ LinearMap.ker l)

def gap (x y : S → Fin (d+2) → G) (s u : S) : V :=
  evalPair l (x s) (x u) - evalPair l (y s) (y u)

include hl in
theorem average_diag (h : Match a t x y) :
    (Fintype.card S : ℚ) • (∑ s, gap l x y s s) = ∑ s, ∑ u, gap l x y s u := by
  calc
    _ = ∑ b : S, ∑ s, gap l x y s (b*s) := by
      rw [Nat.cast_smul_eq_nsmul,← Finset.card_univ,← Finset.sum_const]
      exact Finset.sum_congr rfl fun b _ => equal_pairs l hl h h h (rotate h b)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Equiv.sum_comp (Equiv.mulRight s) (gap l x y s)

include hl in
theorem average_axes (h : Match a t x y) :
    ∑ s, ∑ u, gap l x y s u =
      (Fintype.card S : ℚ) •
        ((∑ s, (evalPair l (x s) 1 - evalPair l (y s) 1)) +
         (∑ s, (evalPair l 1 (x s) - evalPair l 1 (y s)))) := by
  have he (s u : S) : gap l x y s u =
      (evalPair l (x s) (x u) - evalPair l (y s) (x u)) +
      (evalPair l (y s) (x u) - evalPair l (y s) (y u)) := by
    rw [gap,sub_add_sub_cancel]
  simp only [he,Finset.sum_add_distrib,smul_add]
  congr 1
  · rw [Finset.sum_comm,Nat.cast_smul_eq_nsmul,← Finset.card_univ,← Finset.sum_const]
    exact Finset.sum_congr rfl fun u _ =>
      equal_pairs l hl h h (fixed_word a (x u)) (fixed_word a 1)
  · rw [Nat.cast_smul_eq_nsmul,← Finset.card_univ,← Finset.sum_const]
    exact Finset.sum_congr rfl fun s _ =>
      equal_pairs l hl (fixed_word a (y s)) (fixed_word a 1) h h

include hl in
theorem split_axes (h : Match a t x y) :
    ∑ s, gap l x y s s =
        (∑ s, (evalPair l (x s) 1 - evalPair l (y s) 1)) +
        (∑ s, (evalPair l 1 (x s) - evalPair l 1 (y s))) := by
  have he := (average_diag l hl h).trans (average_axes l hl h)
  have hn : (Fintype.card S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← sub_eq_zero,← smul_sub,smul_eq_zero] at he
  exact sub_eq_zero.mp (he.resolve_left hn)

#print axioms average_diag
#print axioms average_axes
#print axioms split_axes

end WeightProof.Copies
