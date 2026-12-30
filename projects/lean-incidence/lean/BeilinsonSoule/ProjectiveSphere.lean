module

public import BeilinsonSoule.WebJets

/-!
The linear identities for the three coordinate tests on the sphere.
The test functional can already be restricted to the subring of bounded
measurable functions.  The analytic change of variables is an input.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Projective.Sphere

open Finset

abbrev Vec (A : Type*) := A × A × A

variable {A I F : Type*} [CommRing A] [Field F] [CharZero F]

def dx (a b : Vec A) := a.2.1*b.2.2-a.2.2*b.2.1
def dy (a b : Vec A) := a.2.2*b.1-a.1*b.2.2
def dz (a b : Vec A) := a.1*b.2.1-a.2.1*b.1

def det (a b c : Vec A) := dx a b*c.1+dy a b*c.2.1+dz a b*c.2.2

theorem expand (a b c d : Vec A) :
    det (b-a) (c-a) (d-a) = det b c d - det a c d + det a b d - det a b c := by
  simp only [det, dx, dy, dz, Prod.fst_sub, Prod.snd_sub]
  ring

theorem derivative (a b v : Vec A) (s t : A) :
    det v (v-s • a) b + det v a (v-t • b) = -(s+t) * det v a b := by
  simp [det, dx, dy, dz]
  ring

theorem sum_tests (a b : Vec A) (s : Finset I) (z : I → Vec A) :
    (a.1+b.1+2*∑ i ∈ s, (z i).1)*dx a b +
    (a.2.1+b.2.1+2*∑ i ∈ s, (z i).2.1)*dy a b +
    (a.2.2+b.2.2+2*∑ i ∈ s, (z i).2.2)*dz a b =
    (∑ i ∈ s, det a b (z i)) + (∑ i ∈ s, det a b (z i)) := by
  simp only [det, sum_add_distrib, ← mul_sum]
  unfold dx dy dz
  ring

/-- The determinant coefficients have zero boundary on each block. -/
theorem boundary (L : A →+ F) (a b : Vec A) (s : Finset I) (z : I → Vec A)
    (hx : L ((a.1+b.1+2*∑ i ∈ s, (z i).1)*dx a b) = 0)
    (hy : L ((a.2.1+b.2.1+2*∑ i ∈ s, (z i).2.1)*dy a b) = 0)
    (hz : L ((a.2.2+b.2.2+2*∑ i ∈ s, (z i).2.2)*dz a b) = 0) :
    ∑ i ∈ s, L (det a b (z i)) = 0 := by
  have H := congrArg L (sum_tests a b s z)
  rw [map_add, map_add, hx, hy, hz, zero_add, zero_add, map_add, map_sum,
    ← two_mul] at H
  exact (mul_eq_zero.mp H.symm).resolve_left two_ne_zero

omit [CharZero F] in
/-- Normalization on an oriented quadruple after the support and
zero-boundary conditions. -/
theorem normalize (L : A →+ F) (a b c d : Vec A)
    (ab : L (det a b c) + L (det a b d) = 0)
    (ac : -L (det a b c) + L (det a c d) = 0)
    (bc : L (det a b c) + L (det b c d) = 0) :
    L (det (b-a) (c-a) (d-a)) = 4 * L (det b c d) := by
  rw [expand,map_sub,map_add,map_sub,eq_neg_of_add_eq_zero_right ab,
    eq_neg_of_add_eq_zero_right ac,neg_neg,eq_neg_of_add_eq_zero_right bc]
  ring

end BeilinsonSoule.Projective.Sphere
