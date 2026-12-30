module

public import BeilinsonSoule.CoordinateBoundary

/-!
Dennis–Stein identities used for a union of coordinate components.
The conclusions hold for every pairing satisfying the three relations.
No identification with the K-theory of a ring is assumed or proved here.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Coordinate

open Finset

structure DS (R W : Type*) [CommRing R] [AddCommGroup W] where
  ev : R → R → W
  flip : ∀ a b, IsUnit (1+a*b) → ev a b = -ev (-b) (-a)
  plus : ∀ a b c, IsUnit (1+a*b) → IsUnit (1+a*c) →
    ev a b + ev a c = ev a (b+c+a*b*c)
  times : ∀ a b c, IsUnit (1+a*(b*c)) →
    ev a (b*c) = ev (a*b) c + ev (a*c) b

namespace DS

variable {R W I : Type*} [CommRing R] [AddCommGroup W] (d : DS R W)

theorem one (a : R) (u : IsUnit (1+a)) : d.ev a 1 = 0 := by
  have h := d.times a 1 1 (by simpa using u)
  simpa using h.symm

theorem translate {a b : R} (e : a*b = 0) (u : IsUnit (1+a)) :
    d.ev a b = d.ev a (1+b) := by
  have h := d.plus a 1 b (by simpa using u) (by simp [e])
  rw [d.one a u,zero_add,mul_one,e,add_zero] at h
  exact h

theorem add_right {a b c : R} (e : a*b = 0) (f : a*c = 0) :
    d.ev a (b+c) = d.ev a b + d.ev a c := by
  rw [d.plus a b c (by simp [e]) (by simp [f]), e, zero_mul, add_zero]

theorem add_left {a b c : R} (e : a*c = 0) (f : b*c = 0) :
    d.ev (a+b) c = d.ev a c + d.ev b c := by
  rw [d.flip (a+b) c (by simp [add_mul,e,f]), d.flip a c (by simp [e]),
    d.flip b c (by simp [f]), neg_add, d.add_right (by simp [mul_comm c a,e])
      (by simp [mul_comm c b,f]), neg_add]

theorem zero_right (a : R) : d.ev a 0 = 0 := by
  have h := d.add_right (mul_zero a) (mul_zero a)
  simpa using h.symm

theorem zero_left (a : R) : d.ev 0 a = 0 := by
  rw [d.flip 0 a (by simp),neg_zero,d.zero_right,neg_zero]

variable [DecidableEq I] (x : I → R)

theorem expand (s : Finset I) (a : R) (zero : a * ∏ i ∈ s, x i = 0) :
    d.ev a (∏ i ∈ s, x i) =
      ∑ i ∈ s, d.ev (a * ∏ j ∈ s.erase i, x j) (x i) := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    simp only [prod_empty,mul_one] at zero
    simp [zero,d.zero_left]
  | @insert k s hk ih =>
    rw [prod_insert hk] at zero ⊢
    rw [sum_insert hk,erase_insert hk,d.times _ _ _ (by simp [zero]),
      add_comm,ih (a*x k) (by rw [mul_assoc,zero])]
    congr 1
    exact sum_congr rfl fun j hj => by
      have ne : j ≠ k := fun he => hk (he ▸ hj)
      rw [erase_insert_of_ne ne.symm, prod_insert (notMem_mono (erase_subset _ _) hk),
        mul_assoc]

def edge (s : Finset I) (z : ∏ i ∈ s, x i = 0) (i : I) (hi : i ∈ s) : R →+ W where
  toFun a := d.ev (a * ∏ j ∈ s.erase i, x j) (x i)
  map_zero' := by simp [d.zero_left]
  map_add' a b := by
    rw [add_mul]
    exact d.add_left (by rw [mul_assoc,prod_erase_mul _ _ hi,z,mul_zero])
      (by rw [mul_assoc,prod_erase_mul _ _ hi,z,mul_zero])

theorem factor (s : Finset I) (z : ∏ i ∈ s, x i = 0) (i : I) (hi : i ∈ s) (a : R) :
    d.edge x s z i hi (x i * a) = 0 := by
  change d.ev (x i * a * ∏ j ∈ s.erase i, x j) (x i) = 0
  rw [mul_comm (x i) a, mul_assoc, mul_prod_erase _ _ hi,z,mul_zero,d.zero_left]

theorem total (s : Finset I) (z : ∏ i ∈ s, x i = 0) (a : R) :
    ∑ i ∈ s, d.ev (a * ∏ j ∈ s.erase i, x j) (x i) = 0 := by
  rw [← d.expand x s a (by rw [z,mul_zero]),z,d.zero_right]

theorem mixed (s t : Finset I) (h : Disjoint s t)
    (z : ∏ i ∈ s ∪ t, x i = 0) (a b : R) :
    d.ev (a * ∏ i ∈ s, x i) (b * ∏ i ∈ t, x i) =
      ∑ i ∈ t, d.ev ((a*b) * ∏ j ∈ (s ∪ t).erase i, x j) (x i) := by
  rw [prod_union h] at z
  have e : (a * ∏ i ∈ s, x i) * (∏ i ∈ t, x i) = 0 := by
    rw [mul_assoc,z,mul_zero]
  have f : (a * ∏ i ∈ s, x i) * b * (∏ i ∈ t, x i) = 0 := by
    rw [mul_right_comm,e,zero_mul]
  rw [d.times _ _ _ (by rw [← mul_assoc,f];simp),e,d.zero_left,add_zero,
    d.expand x t _ f]
  refine sum_congr rfl fun i hi => ?_
  have eq : (s ∪ t).erase i = s ∪ t.erase i := by
    ext j
    by_cases q : j = i
    · simp [q,disjoint_left.mp h.symm hi]
    · simp [q]
  rw [eq,prod_union (h.mono_right (erase_subset _ _)),mul_right_comm a _ b,
    mul_assoc (a*b)]

theorem positive [Module ℚ W] (p : ℕ) (ann : ∀ a : R, p • a = 0) (hp : p ≠ 0)
    (s : Finset I) (z : ∏ i ∈ s, x i = 0) (i : I) (hi : i ∈ s) (a : R) :
    d.edge x s z i hi a = 0 := by
  have h : (p : ℚ) • d.edge x s z i hi a = 0 := by
    rw [Nat.cast_smul_eq_nsmul,← map_nsmul,ann,map_zero]
  exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast hp)

end DS
end BeilinsonSoule.Coordinate
