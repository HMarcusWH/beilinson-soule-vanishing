import HornFlag

/-!
Stabilizing first preserves failure of the weight test. Two classes of infinite groups can replace a finite group.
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

def CleanRoute (U : Subgroup (Single F n)) : Prop :=
  VirtuallyFree U ∨ ∃ L : Subgroup U, L.FiniteIndex ∧ Flag.Triangular (U.subtype.comp L.subtype)

def Relaxed (a b : Disc F (d+1)) : Prop :=
  ∃ (k : ℕ) (u : Disc F (d+1)) (n : ℕ) (x y : ListAt F n (d+1)) (U : Subgroup (Single F n)),
    0 < k ∧ row x = u * a^k ∧ row y = u * b^k ∧ Tracks U x y ∧ CleanRoute U

theorem finite_route (U : Subgroup (Single F n)) [Finite U] : CleanRoute U := by
  refine Or.inr ⟨⊥,inferInstance,Flag.triangular_conj 1 ?_⟩
  intro a i j h
  have ha : a.val = 1 := a.prop
  change (1 * a.val.val * (1 : Single F n)⁻¹).val i j = _
  rw [ha,Subgroup.coe_one,mul_one,inv_one,mul_one]
  change (1 : Mat F n) i j = _
  rw [Matrix.one_apply,ite_eq_right (by intro e; subst j; omega)]

theorem relax {a b : Disc F (d+1)} (h : Possible a b) : Relaxed a b := by
  obtain ⟨k,u,n,x,y,hk,hx,hy,G,gg,fg,f,v,h⟩ := h
  let : Finite f.range := Set.finite_range f
  refine ⟨k,u,n,x,y,f.range,hk,hx,hy,⟨v,fun i => ?_⟩,finite_route _⟩
  obtain ⟨t,ht⟩ := h i
  exact ⟨f t,⟨t,rfl⟩,ht⟩

theorem survives_step {a b : Disc F (d+1)} (h : Pure (letter a - letter b))
    (hf : ¬ Possible a b)
    (he : onResidue F (d+1) ((output F _).mkQ (letter a - letter b)) =
      (2:ℚ)^q • (output F _).mkQ (letter a - letter b))
    {x y : ListAt F n (d+1)} {u : Disc F (d+1)} (hk : 0 < k)
    (hx : row x = u * a^k) (hy : row y = u * b^k) :
    Fails q ⟨n,x,y⟩ := by
  intro hf'
  have hz : (output F (d+1)).mkQ (chain (sieve ⟨n,x,y⟩ q (d+1))) = 0 :=
    extends_zero (possible_extends hf')
  have hh : chain (⟨n,x,y⟩ : Pair F (d+1)) = (k:ℚ) • (letter a - letter b) := by
    change letter (row x) - letter (row y) = _
    rw [hx,hy,letter_mul,letter_mul,letter_pow,letter_pow,add_sub_add_left_eq_sub,smul_sub]
  rw [sieve_value,hh,map_smul,map_smul,isolate_fixed he,smul_eq_zero] at hz
  have ha := hz.resolve_left (denominator_nonzero _ _)
  exact hf (extends_possible (zero_extends h ((smul_eq_zero.mp ha).resolve_left
    (by exact_mod_cast hk.ne'))))

#print axioms finite_route
#print axioms relax
#print axioms survives_step

end WeightProof.Horn
