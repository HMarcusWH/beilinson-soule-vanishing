module

public import BeilinsonSoule.CoordinateBoundary

/-!
The signed prism identity on unnormalized chains. Horizontal and
interior faces are indexed by the cuts between vertex indices.
All other deletions must vanish on the given input cycle.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Coordinate

open Finset

variable {W Y : Type*} [AddCommGroup W] [AddCommGroup Y]

theorem prism (m : ℕ) (d : ℕ → W →+ Y) (h : ℕ → W) (v : ℕ → Y)
    (left : ∀ i ≤ m, d i (h i) = v i)
    (right : ∀ i ≤ m, d (i+1) (h i) = v (i+1))
    (side : ∀ i ≤ m, ∀ j ≤ m+1, j ≠ i → j ≠ i+1 → d j (h i) = 0) :
    (∑ j ∈ range (m+2), (-1:ℤ)^j • d j (∑ i ∈ range (m+1), (-1:ℤ)^i • h i)) =
      v 0 - v (m+1) := by
  simp only [map_sum,map_zsmul,Finset.smul_sum]
  rw [sum_comm]
  have sign (i : ℕ) : (-1:ℤ)^i * (-1:ℤ)^i = 1 := by rw [← mul_pow]; simp
  have two (i : ℕ) (hi : i ∈ range (m+1)) :
      (∑ j ∈ range (m+2), (-1:ℤ)^j • (-1:ℤ)^i • d j (h i)) = v i - v (i+1) := by
    have le : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
    have sub : ({i,i+1} : Finset ℕ) ⊆ range (m+2) := by
      intro j hj
      simp at hj ⊢
      omega
    rw [← sum_subset sub]
    · rw [sum_pair (by omega : i ≠ i+1), left i le,right i le,smul_smul,smul_smul,
        sign,pow_succ',mul_assoc,sign]
      simp [sub_eq_add_neg]
    · intro j hj hj'
      simp only [mem_insert,mem_singleton,not_or] at hj'
      rw [side i le j (Nat.le_of_lt_succ (mem_range.mp hj)) hj'.1 hj'.2,smul_zero,smul_zero]
  rw [sum_congr rfl two]
  exact sum_range_sub' v (m+1)

end BeilinsonSoule.Coordinate
