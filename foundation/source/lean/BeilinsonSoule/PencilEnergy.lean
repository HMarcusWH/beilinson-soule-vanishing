module

public import BeilinsonSoule.PencilFlow
public import BeilinsonSoule.PencilPaths

/-!
Sharp squared norms. The first is a minimum over linear decoders, the
second is a minimum over potentials with a prescribed terminal difference.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Pencil

open Finset

def energy (a : ℕ → ℚ) := ∑ i ∈ range 450, a i ^ 2

theorem errorFormula (a b : ℕ → ℚ) :
    energy (fun i => a i - b i) =
      energy a + energy b - 2 * ∑ i ∈ range 450, a i * b i := by
  unfold energy
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  ring

theorem nonnegative (a : ℕ → ℚ) : 0 ≤ energy a :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem unique {a b : ℕ → ℚ} (h : energy (fun i => a i - b i) = 0) :
    ∀ i < 450, a i = b i := by
  have he := (sum_eq_zero_iff_of_nonneg
    (s := range 450) (f := fun i => (a i - b i)^2) (fun _ _ => sq_nonneg _)).mp h
  intro i hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (he i (mem_range.mpr hi)))

theorem cross {z : ℕ → ℚ} (h : Reads z) :
    (∑ i ∈ range 450, z i * flow i) = 3/20 := by
  calc
    _ = (∑ i ∈ range 450, z i * gradient voltage i) / 240 := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl ?_
      intro i _
      unfold flow
      ring
    _ = _ := by
      rw [h voltage]
      norm_num [voltage,terminals.2.2.1,terminals.2.2.2]

theorem exactEnergy : energy flow = 3/20 := by
  unfold energy
  simp only [sq]
  exact cross reads

theorem minimum {z : ℕ → ℚ} (h : Reads z) :
    3/20 ≤ energy z ∧ (energy z = 3/20 → ∀ i < 450, z i = flow i) := by
  have e := errorFormula z flow
  rw [cross h, exactEnergy] at e
  constructor
  · linarith only [e, nonnegative (fun i => z i - flow i)]
  · intro he
    exact unique (by linarith only [e,he])

def normalized (v : ℕ) := voltage v / 36

theorem unitDrop : normalized 31 - normalized 0 = 1 := by
  norm_num [normalized,voltage,terminals.2.2.1,terminals.2.2.2]

theorem crossDrop {w : ℕ → ℚ} (h : w 31 - w 0 = 1) :
    (∑ i ∈ range 450, gradient w i * gradient normalized i) = 20/3 := by
  calc
    _ = 20/3 * ∑ i ∈ range 450, flow i * gradient w i := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro i _
      unfold flow gradient normalized
      ring
    _ = _ := by rw [reads w, h, mul_one]

theorem attained : energy (gradient normalized) = 20/3 := by
  unfold energy
  simp only [sq]
  exact crossDrop unitDrop

theorem residual {w : ℕ → ℚ} (h : w 31 - w 0 = 1) :
    20/3 ≤ energy (gradient w) ∧ (energy (gradient w) = 20/3 →
      ∀ i < 450, gradient w i = gradient normalized i) := by
  have e := errorFormula (gradient w) (gradient normalized)
  rw [crossDrop h, attained] at e
  constructor
  · linarith only [e, nonnegative (fun i => gradient w i - gradient normalized i)]
  · intro he
    exact unique (by linarith only [e,he])

end BeilinsonSoule.Pencil
