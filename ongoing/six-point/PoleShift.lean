import PoleFaces

/-!
The balanced shift sends second-block constants to the first block.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open Matrix Polynomial WeightProof.Integral WeightProof.Polar

variable {m : ℕ}


def raise (p q : Polynomial F) := X * p + C (q.coeff 0)

def upwards (F : Type) [Field F] (m : ℕ) : Board F (Tags m) where
  toFun x := triple (fun i => raise (x (lo i)) (x (hi i))) (fun i => (x (hi i)).divX)
    (x (tip m))
  map_add' x y := by
    refine tags_ext ?_ ?_ ?_
    · intro i
      simp only [Pi.add_apply,at_lo,raise,coeff_add,map_add,mul_add]
      abel
    · intro i
      simp only [Pi.add_apply,at_hi,divX_add]
    · rfl
  map_smul' c x := by
    change _ = c • _
    refine tags_ext ?_ ?_ ?_
    · intro i
      simp only [Pi.smul_apply,at_lo,raise,smul_eq_C_mul,coeff_C_mul,map_mul]
      ring
    · intro i
      apply Polynomial.ext
      intro n
      simp only [Pi.smul_apply,at_hi,coeff_divX,coeff_smul]
    · rfl

def exchangeRows (F : Type) [Field F] (m : ℕ) : Board F (Tags m) where
  toFun x := triple (fun i => x (hi i)) (fun i => x (lo i)) (x (tip m))
  map_add' x y := by
    apply tags_ext <;> simp only [Pi.add_apply,at_lo,at_hi,at_tip,implies_true]
  map_smul' c x := by
    change _ = c • _
    apply tags_ext <;> simp only [Pi.smul_apply,at_lo,at_hi,at_tip,implies_true]

theorem up_lo (x : Full F m) (i : Fin m) :
    upwards F m x (lo i) = raise (x (lo i)) (x (hi i)) := by
  simp [upwards,at_lo]

theorem up_hi (x : Full F m) (i : Fin m) :
    upwards F m x (hi i) = (x (hi i)).divX := by
  simp [upwards,at_hi]

theorem up_tip (x : Full F m) : upwards F m x (tip m) = x (tip m) := rfl

theorem swap_lo (x : Full F m) (i : Fin m) :
    exchangeRows F m x (lo i) = x (hi i) := by
  simp [exchangeRows,at_lo]

theorem swap_hi (x : Full F m) (i : Fin m) :
    exchangeRows F m x (hi i) = x (lo i) := by
  simp [exchangeRows,at_hi]

theorem swap_tip (x : Full F m) : exchangeRows F m x (tip m) = x (tip m) := rfl

theorem div_raise (p q : Polynomial F) : (raise p q).divX = p := by
  apply Polynomial.ext
  intro n
  rw [coeff_divX,raise,coeff_add,coeff_X_mul,coeff_C]
  simp

theorem raise_div (p q : Polynomial F) : raise q.divX (raise p q) = q := by
  unfold raise
  rw [coeff_add,coeff_X_mul_zero,zero_add,coeff_C_zero,X_mul_divX_add]

theorem up_swap (F : Type) [Field F] (m : ℕ) :
    upwards F m * exchangeRows F m * upwards F m = exchangeRows F m := by
  apply LinearMap.ext
  intro x
  apply tags_ext
  · intro i
    rw [Module.End.mul_apply,Module.End.mul_apply,up_lo,swap_lo,swap_hi,up_hi,up_lo,
      swap_lo,raise_div]
  · intro i
    rw [Module.End.mul_apply,Module.End.mul_apply,up_hi,swap_hi,up_lo,swap_hi,div_raise]
  · rfl

theorem swap_swap (F : Type) [Field F] (m : ℕ) :
    exchangeRows F m * exchangeRows F m = 1 := by
  apply LinearMap.ext
  intro x
  apply tags_ext
  · intro i
    rw [Module.End.mul_apply,swap_lo,swap_hi,Module.End.one_apply]
  · intro i
    rw [Module.End.mul_apply,swap_hi,swap_lo,Module.End.one_apply]
  · rfl

def shiftUnit (F : Type) [Field F] (m : ℕ) : (Board F (Tags m))ˣ :=
  ⟨upwards F m,exchangeRows F m * upwards F m * exchangeRows F m,
    by rw [← mul_assoc,← mul_assoc,up_swap,swap_swap],
    by rw [mul_assoc,mul_assoc,← mul_assoc (upwards F m),up_swap,swap_swap]⟩

#print axioms up_lo
#print axioms up_hi
#print axioms up_tip
#print axioms swap_lo
#print axioms swap_hi
#print axioms swap_tip
#print axioms div_raise
#print axioms raise_div
#print axioms up_swap
#print axioms swap_swap

end WeightProof.Pole
