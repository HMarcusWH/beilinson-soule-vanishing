import TwoDiagonal
import TwoPower

/-!
On degree four the tensor square multiplies the reduced diagonal by sixteen. Subtraction therefore produces an actual primitive class.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.TwoTerm

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton

variable {f : G →* Single F 2}

variable [Infinite F]

theorem dies_one (hf : Special f) (x : Hom G 1) : induced f x = 0 := by
  rw [induced_one,no_first hf,map_zero]

theorem square_one (hf : Special f) (x : Hom G 1) : induced (tens f f) x = 0 := by
  rw [induced_one,tensor_psi (by decide) hf,no_first hf,map_zero,map_zero]

theorem square_two (hf : Special f) (x : Hom G 2) :
    induced (tens f f) x = (4:ℚ) • induced f x := by
  rw [induced_two (square_one hf),induced_two (dies_one hf),tensor_psi (by decide) hf,
    second_power hf,map_smul]

theorem square_cross (hf : Special f) (e : p+q=4) (hp : 0 < p) (hq : 0 < q)
    (u : Hom G p) (v : Hom G q) :
    (16:ℚ) • movePairs f 4 (cross e u v) = movePairs (tens f f) 4 (cross e u v) := by
  rw [pairs_cross,pairs_cross]
  rcases (show p = 1 ∨ q = 1 ∨ (p = 2 ∧ q = 2) by omega) with rfl|rfl|⟨rfl,rfl⟩
  · rw [dies_one hf,square_one hf,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,smul_zero]
  · rw [dies_one hf,square_one hf,map_zero,map_zero,smul_zero]
  rw [square_two hf,square_two hf,map_smul (both F e),LinearMap.smul_apply,map_smul,
    smul_smul,show (4:ℚ)*4 = 16 by norm_num]

theorem pure_difference (hf : Special f) (x : Hom G 4) :
    reduced F 4 ((16:ℚ) • induced f x - induced (tens f f) x) = 0 := by
  rw [map_sub,map_smul,reduced_induced,reduced_induced]
  let L := (16:ℚ) • movePairs f 4 - movePairs (tens f f) 4
  refine mixed_span (MonoidHom.id G) (MonoidHom.id G) (by decide : 0 < 4)
    (LinearMap.ker L) ?_ x
  intro p q e hp hq u v
  exact sub_eq_zero.mpr (square_cross hf e hp hq u v)

theorem pure_image (hf : Special f) (x : Hom G 4) :
    (16:ℚ) • induced f x - induced (tens f f) x =
    includePrim F 4 ((16:ℚ) • symbol f x - symbol (tens f f) x) := by
  have he := recovered (by decide : 0 < 4) _ (pure_difference hf x)
  rw [map_sub,map_smul] at he
  exact he.symm

theorem pure_iff (hf : Special f) (x : Hom G 4) :
    (16:ℚ) • induced f x - induced (tens f f) x = 0 ↔ detect 2 f x = 0 := by
  rw [pure_image hf,map_eq_zero_iff _ prim_injective,fourth_iff hf]

#print axioms dies_one
#print axioms square_one
#print axioms square_two
#print axioms square_cross
#print axioms pure_difference
#print axioms pure_image
#print axioms pure_iff

end WeightProof.TwoTerm
