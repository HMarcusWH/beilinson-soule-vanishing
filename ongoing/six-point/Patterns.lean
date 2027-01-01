import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-!
Finite zero-pattern bound for the signed pentad tests in Forest.md, §2.
Each witness can live in its own field, including a different characteristic.
The subset sum argument is due to Nelson, arXiv:1605.04288, Theorem 2.1.
-/

namespace SixPoint.Patterns
open Finset MvPolynomial

variable {I J σ : Type*} (S : I → Finset J) (f : J → MvPolynomial σ ℤ)
    (F : I → Type*) [∀ i, Field (F i)] (ev : ∀ i, MvPolynomial σ ℤ →+* F i)
    (distinct : Function.Injective S)
    (witness : ∀ i j, j ∈ S i ↔ ev i (f j) ≠ 0)

include distinct witness in
/-- At a witness of smallest support among differing summands, precisely one
of the remaining products survives. The witnesses need no common overfield. -/
theorem subset_sum_injective :
    Function.Injective (fun A : Finset I => ∑ i ∈ A, ∏ j ∈ S i, f j) := by
  classical
  intro A B heq
  let p := fun i => ∏ j ∈ S i, f j
  change A.sum p = B.sum p at heq
  have hd : (A \ B).sum p = (B \ A).sum p := by
    rw [← sub_eq_zero, sum_sdiff_sub_sum_sdiff, heq, sub_self]
  let D := A \ B ∪ B \ A
  by_contra hab
  have hn : D.Nonempty := by
    by_contra h
    obtain ⟨hl, hr⟩ := union_eq_empty.mp (not_nonempty_iff_eq_empty.mp h)
    exact hab (Subset.antisymm (sdiff_eq_empty_iff_subset.mp hl) (sdiff_eq_empty_iff_subset.mp hr))
  obtain ⟨i, hi, hmin⟩ := exists_min_image D (fun a => (S a).card) hn
  have hnz : ev i (p i) ≠ 0 := by
    unfold p
    rw [map_prod, prod_ne_zero_iff]
    exact fun j hj => (witness i j).mp hj
  have hz (a : I) (ha : a ∈ D) (hne : a ≠ i) : ev i (p a) = 0 := by
    have hns : ¬ S a ⊆ S i := fun hs =>
      hne (distinct (eq_of_subset_of_card_le hs (hmin a ha)))
    obtain ⟨j, hj, hj'⟩ := not_subset.mp hns
    unfold p
    rw [map_prod]
    exact prod_eq_zero hj (not_ne_iff.mp (fun h => hj' ((witness i j).mpr h)))
  have isolate (U : Finset I) (hu : U ⊆ D) :
      ev i (U.sum p) = if i ∈ U then ev i (p i) else 0 := by
    rw [map_sum]
    split
    · exact sum_eq_single_of_mem i ‹_› (fun a ha => hz a (hu ha))
    · exact sum_eq_zero fun a ha => hz a (hu ha) (by
        rintro rfl
        contradiction)
  have he := congrArg (ev i) hd
  rw [isolate _ subset_union_left, isolate _ subset_union_right] at he
  rcases mem_union.mp hi with h | h
  · have h' : i ∉ B \ A := fun h₂ => (mem_sdiff.mp h).2 (mem_sdiff.mp h₂).1
    rw [ite_eq_left h, ite_eq_right h'] at he
    exact hnz he
  · have h' : i ∉ A \ B := fun h₂ => (mem_sdiff.mp h).2 (mem_sdiff.mp h₂).1
    rw [ite_eq_left h, ite_eq_right h'] at he
    exact hnz he.symm

/-- Bounding the one-norm of each test controls every coefficient in a product. -/
theorem product_coeff_bound
    (height : ∀ j, ∑ m ∈ (f j).support, |(f j).coeff m| ≤ 32)
    (T : Finset J) (d : σ →₀ ℕ) :
    |(∏ j ∈ T, f j).coeff d| ≤ (32 : ℤ) ^ T.card := by
  classical
  induction T using Finset.induction_on generalizing d with
  | empty =>
    rw [prod_empty, coeff_one, card_empty, pow_zero]
    split <;> simp
  | @insert j T hj ih =>
    rw [prod_insert hj, coeff_mul, card_insert_of_notMem hj, pow_succ']
    let U := (antidiagonal d).image Prod.fst
    have inj : Set.InjOn (fun a : (σ →₀ ℕ) × (σ →₀ ℕ) => a.1) ↑(antidiagonal d) := by
      intro a ha b hb he
      apply Prod.ext he
      have h := (mem_antidiagonal.mp ha).trans (mem_antidiagonal.mp hb).symm
      change a.1 = b.1 at he
      rw [he] at h
      exact add_left_cancel h
    have hU : ∑ a ∈ U, |(f j).coeff a| ≤ 32 := by
      have he : ∑ a ∈ (f j).support, |(f j).coeff a| =
          ∑ a ∈ U ∪ (f j).support, |(f j).coeff a| :=
        sum_subset subset_union_right (by
          intro a _ h
          rw [notMem_support_iff.mp h, abs_zero])
      exact (sum_le_sum_of_subset_of_nonneg subset_union_left
        (fun _ _ _ => abs_nonneg _)).trans (he ▸ height j :
          ∑ a ∈ U ∪ (f j).support, |(f j).coeff a| ≤ 32)
    calc
      _ ≤ ∑ a ∈ antidiagonal d, |(f j).coeff a.1 * (∏ k ∈ T, f k).coeff a.2| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ antidiagonal d, |(f j).coeff a.1| * (32 : ℤ)^T.card := by
        apply sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ih a.2) (abs_nonneg _)
      _ = (∑ a ∈ U, |(f j).coeff a|) * (32 : ℤ)^T.card := by
        unfold U
        rw [sum_image inj, sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hU (pow_nonneg (by decide) _)

/-- Stars and bars, restricted to a finite collection of exponent vectors. -/
theorem exponent_card {k N : ℕ} (V : Finset (Fin k →₀ ℕ))
    (hV : ∀ d ∈ V, ∑ i ∈ d.support, d i ≤ N) :
    V.card ≤ (N + k).choose k := by
  let upto (i : Fin k) := univ.filter (fun j : Fin k => j ≤ i)
  let marks (d : Fin k →₀ ℕ) (i : Fin k) := (∑ j ∈ upto i, d j) + i.val
  have increasing (d : Fin k →₀ ℕ) : StrictMono (marks d) := by
    intro i j hij
    have incl : upto i ⊆ upto j := by
      intro t ht
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.trans hij.le⟩
    exact Nat.add_lt_add_of_le_of_lt (sum_le_sum_of_subset incl) hij
  rw [← card_range (N + k), ← card_powersetCard]
  refine card_le_card_of_injOn (fun d => univ.image (marks d)) ?_ ?_
  · intro d hd
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      have h : ∑ j ∈ upto i, d j ≤ ∑ j ∈ d.support, d j :=
        sum_le_sum_of_ne_zero (fun t _ hn => Finsupp.mem_support_iff.mpr hn)
      exact mem_range.mpr (Nat.add_lt_add_of_le_of_lt (h.trans (hV d hd)) i.isLt)
    · rw [card_image_of_injective _ (increasing d).injective, card_univ, Fintype.card_fin]
  · intro d _ e _ h
    have hm : marks d = marks e := by
      apply ((increasing d).range_inj_of_wellFoundedLT (increasing e)).mp
      ext a
      simpa only [mem_image, mem_univ, true_and, Set.mem_range] using
        (Finset.ext_iff.mp h a)
    ext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hle : i ∈ upto i := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
      have he : ∑ j ∈ (upto i).erase i, d j = ∑ j ∈ (upto i).erase i, e j := by
        apply sum_congr rfl
        intro j hj
        have hji := mem_erase.mp hj
        exact ih j (lt_of_le_of_ne (mem_filter.mp hji.2).2 hji.1)
      have hs := Nat.add_right_cancel (congrFun hm i)
      rw [← add_sum_erase _ _ hle, ← add_sum_erase _ e hle, he] at hs
      exact Nat.add_right_cancel hs

/-- The complete finite inequality in §2. There are #I distinct witnessed
patterns of #J degree-four tests in k variables, with coefficient one-norm
at most 32 per test. -/
theorem pattern_count {k : ℕ} [Fintype I] [Fintype J]
    (tests : J → MvPolynomial (Fin k) ℤ)
    (evaluate : ∀ i, MvPolynomial (Fin k) ℤ →+* F i)
    (hinj : Function.Injective S)
    (hw : ∀ i j, j ∈ S i ↔ evaluate i (tests j) ≠ 0)
    (degree : ∀ j, (tests j).totalDegree ≤ 4)
    (height : ∀ j, ∑ m ∈ (tests j).support, |(tests j).coeff m| ≤ 32) :
    2 ^ Fintype.card I ≤ (2 * (Fintype.card I * 32 ^ Fintype.card J) + 1) ^
      (4 * Fintype.card J + k).choose k := by
  classical
  let p := fun i => ∏ j ∈ S i, tests j
  let V := univ.biUnion (fun i => (p i).support)
  let B := Fintype.card I * 32 ^ Fintype.card J
  have hV : V.card ≤ (4 * Fintype.card J + k).choose k := by
    apply exponent_card
    intro d hd
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hd
    have hdeg : (p i).totalDegree ≤ 4 * Fintype.card J := by
      calc
        _ ≤ ∑ j ∈ S i, (tests j).totalDegree := totalDegree_finsetProd _ _
        _ ≤ ∑ _j ∈ S i, 4 := sum_le_sum (fun j _ => degree j)
        _ = 4 * (S i).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ (card_le_univ _)
    by_contra! h
    exact (mem_support_iff.mp hi) (coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hdeg h))
  have hcoeff (A : Finset I) (d : Fin k →₀ ℕ) :
      |(A.sum p).coeff d| ≤ (B : ℤ) := by
    rw [coeff_sum]
    calc
      _ ≤ ∑ i ∈ A, |(p i).coeff d| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ A, ((32 ^ Fintype.card J : ℕ) : ℤ) := by
        apply sum_le_sum
        intro i _
        apply (product_coeff_bound tests height (S i) d).trans
        have h := Nat.pow_le_pow_right (by decide : 0 < 32) (card_le_univ (S i))
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using Int.ofNat_le.mpr h
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        unfold B
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)
  let code (A : Finset I) (d : V) : Fin (2 * B + 1) :=
    ⟨((A.sum p).coeff d.val + (B : ℤ)).toNat, by
      have h := abs_le.mp (hcoeff A d.val)
      omega⟩
  have hcode : Function.Injective code := by
    intro A C he
    apply subset_sum_injective S tests F evaluate hinj hw
    apply MvPolynomial.ext
    intro d
    change (A.sum p).coeff d = (C.sum p).coeff d
    by_cases hd : d ∈ V
    · have h := congrArg Fin.val (congrFun he ⟨d, hd⟩)
      change ((A.sum p).coeff d + (B : ℤ)).toNat =
        ((C.sum p).coeff d + (B : ℤ)).toNat at h
      have ha := abs_le.mp (hcoeff A d)
      have hc := abs_le.mp (hcoeff C d)
      omega
    · have hz (T : Finset I) : (T.sum p).coeff d = 0 := by
        rw [coeff_sum]
        apply sum_eq_zero
        intro i _
        exact notMem_support_iff.mp (fun h => hd (mem_biUnion.mpr ⟨i, mem_univ _, h⟩))
      exact (hz A).trans (hz C).symm
  have hc := Fintype.card_le_of_injective code hcode
  rw [Fintype.card_finset, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hc
  exact hc.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hV)

#print axioms subset_sum_injective
#print axioms product_coeff_bound
#print axioms exponent_card
#print axioms pattern_count
end SixPoint.Patterns
