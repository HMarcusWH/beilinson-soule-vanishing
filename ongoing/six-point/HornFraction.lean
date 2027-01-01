import HornMoore

/-!
Every rational sum of configurations becomes a difference of two objects after clearing denominators.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Horn

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open WeightProof.ConfigK

theorem letter_pow (x : M) (k : ℕ) : letter (x^k) = (k:ℚ) • letter x := by
  induction k with
  | zero => rw [pow_zero,letter_unit,Nat.cast_zero,zero_smul]
  | succ k ih => rw [pow_succ,letter_mul,ih,Nat.cast_succ,add_smul,one_smul]

def Two (x : Words M) : Prop :=
  ∃ (k : ℕ) (a b : M), 0 < k ∧ (k:ℚ) • x = letter a - letter b

theorem two_add {x y : Words M} (h : Two x) (g : Two y) : Two (x+y) := by
  obtain ⟨k,a,b,hk,h⟩ := h
  obtain ⟨l,c,d,hl,g⟩ := g
  refine ⟨k*l,a^l*c^k,b^l*d^k,Nat.mul_pos hk hl,?_⟩
  rw [Nat.cast_mul,smul_add,mul_smul _ _ y,g,mul_comm (k:ℚ),mul_smul,h,
    letter_mul,letter_mul,letter_pow,letter_pow,letter_pow,letter_pow,smul_sub,smul_sub]
  abel

theorem two_single (x : M) (c : ℚ) : Two (c • letter x) := by
  refine ⟨c.den,x^c.num.toNat,x^(-c.num).toNat,Nat.pos_of_ne_zero c.den_ne_zero,?_⟩
  have he : c.num = (c.num.toNat:ℤ) - ((-c.num).toNat:ℤ) := by omega
  rw [← mul_smul,Rat.den_mul_eq_num,letter_pow,letter_pow,← sub_smul]
  congr 1
  exact_mod_cast he

theorem two (x : Words M) : Two x := by
  obtain ⟨x,rfl⟩ := (sumLaws M).mkQ_surjective x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨1,1,1,by decide,by rw [map_zero,smul_zero,sub_self]⟩
  | add x y h g => rw [map_add]; exact two_add h g
  | single a c =>
    have he : Finsupp.single a c = c • atomOf a := by
      rw [atomOf,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul]
    exact two_single a c

#print axioms letter_pow
#print axioms two_add
#print axioms two_single
#print axioms two

end WeightProof.Horn
