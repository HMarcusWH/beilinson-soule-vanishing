module

public import BeilinsonSoule.CoordinateGluing
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
The normal coefficients determine the mixed correction uniquely.
This result takes the coefficient formula and the closedness
congruence as input. It applies to arbitrary abelian output groups.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Coordinate.Faces

open Finset

variable {R W I : Type*} [CommRing R] [AddCommGroup W] [DecidableEq I] [Fintype I]

def outside (x : I → R) (s : Finset I) := ∏ j ∈ univ \ s, x j

def correction (e : I → R →+ W) (a : I → R) := ∑ i, e i (a i)

variable (x : I → R) (reg : Regular x) (e : I → R →+ W)
    (factor : ∀ i r, e i (x i * r) = 0)
    (total : ∀ c, ∑ i, e i c = 0)

include reg factor total in
theorem compatible (a : I → R)
    (pair : ∀ i j, outside x {i,j} * (a i - a j) ∈ cut x {i,j}) :
    correction e a = 0 := by
  obtain ⟨c,hc⟩ := glue x reg univ ∅ (by simp) a fun i _ j _ =>
    cancel_prod x reg (univ \ {i,j}) _ (by simp) (pair i j)
  rw [correction,← total c]
  refine sum_congr rfl fun i hi => ?_
  have h := hc i hi
  simp only [cut,sup_insert,sup_empty,sup_bot_eq,Ideal.mem_span_singleton] at h
  obtain ⟨r,hr⟩ := h
  have g : e i (c - a i) = 0 := by rw [hr,factor]
  rw [map_sub] at g
  exact (sub_eq_zero.mp g).symm

variable (n : ∀ i j, W →+ (R ⧸ cut x {i,j}))
  (formula : ∀ a i j, n i j (correction e a) =
    Ideal.Quotient.mk _ (outside x {i,j} * (a j - a i)))

include reg factor total formula in
theorem separate (a : I → R)
    (zero : ∀ i j, n i j (correction e a) = 0) : correction e a = 0 := by
  refine compatible x reg e factor total a ?_
  intro i j
  have h := zero i j
  rw [formula, Ideal.Quotient.eq_zero_iff_mem] at h
  simpa only [← mul_neg,neg_sub] using (cut x _).neg_mem h

include reg factor total formula in
theorem split (z : W) (b : I → I → R) (diag : ∀ i, b i i = 0)
    (skew : ∀ i j, b j i = -b i j)
    (closed : ∀ i j k, b i j + b j k - b i k ∈ cut x {i,j,k})
    (value : ∀ i j, n i j z = Ideal.Quotient.mk _ (outside x {i,j} * b i j)) :
    ∃! w : W, (∃ a, w = z - correction e a) ∧ ∀ i j, n i j w = 0 := by
  obtain ⟨a,ha⟩ := coboundary x reg univ b diag skew closed
  have good (i j : I) : n i j (correction e a) = n i j z := by
    rw [formula,value, Ideal.Quotient.eq, ← mul_sub]
    exact (cut x _).mul_mem_left _ (ha i (mem_univ _) j (mem_univ _))
  refine ⟨z - correction e a,⟨⟨a,rfl⟩,fun i j => by rw [map_sub,good,sub_self]⟩,?_⟩
  rintro _ ⟨⟨c,rfl⟩,hc⟩
  have lin : correction e (c-a) = correction e c - correction e a := by
    simp [correction,map_sub,sum_sub_distrib]
  have zero : correction e (c-a) = 0 := by
    apply separate x reg e factor total n formula
    intro i j
    rw [lin,map_sub,good]
    have h := hc i j
    rw [map_sub] at h
    exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm
  rw [lin] at zero
  rw [sub_eq_zero.mp zero]

end BeilinsonSoule.Coordinate.Faces
