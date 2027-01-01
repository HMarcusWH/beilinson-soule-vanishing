import SlotIndex

/-!
Polynomial multiplication gives a faithful symbol modulo finite-rank operators.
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


open Polynomial

abbrev Kt (F : Type) [Field F] := FractionRing (Polynomial F)
abbrev Oper (F : Type) [Field F] := Module.End F (Polynomial F)
abbrev j (F : Type) [Field F] := algebraMap (Polynomial F) (Kt F)
abbrev left (F : Type) [Field F] := Algebra.lmul F (Polynomial F)

theorem jin : Function.Injective (j F) :=
  IsFractionRing.injective _ _

theorem jnz {b : Polynomial F} (hb : b ≠ 0) : j F b ≠ 0 :=
  (map_ne_zero_iff _ jin).mpr hb

theorem inverse_left {b : Polynomial F} (hb : b ≠ 0) :
    ∃ S : Oper F, S * left F b = 1 := by
  have h : Function.Injective (left F b) := fun _ _ he => mul_left_cancel₀ hb he
  exact LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr h)

theorem tiny_cancel {b : Polynomial F} (hb : b ≠ 0) {f : Oper F}
    (h : Tiny (left F b * f)) : Tiny f := by
  obtain ⟨S,hS⟩ := inverse_left hb
  have ht := mul_tiny S h
  rwa [← mul_assoc,hS,one_mul] at ht

theorem tiny_remainder {b : Polynomial F} (hb : b ≠ 0) {f : Oper F}
    (hf : f * left F b = 0) : Tiny f := by
  let V := degreeLT F b.natDegree
  have : Module.Finite F V := Module.Finite.equiv (degreeLTEquiv F b.natDegree).symm
  refine Submodule.FG.of_le (tiny_dom (f.comp V.subtype)) ?_
  rintro _ ⟨p,rfl⟩
  have hp : p % b ∈ V := mem_degreeLT.mpr ((degree_mod_lt p hb).trans_le degree_le_natDegree)
  refine ⟨⟨_,hp⟩,?_⟩
  change f (p % b) = f p
  have hz : f (b * (p / b)) = 0 := LinearMap.congr_fun hf (p / b)
  calc
    _ = f (p % b) + f (b * (p / b)) := by rw [hz,add_zero]
    _ = _ := by rw [← map_add,EuclideanDomain.mod_add_div]

def Rep (k : Kt F) (f : Oper F) : Prop :=
  ∃ a b : Polynomial F, b ≠ 0 ∧ j F a = k * j F b ∧ Tiny (left F b * f - left F a)

theorem lift_exists (k : Kt F) : ∃ f : Oper F, Rep k f := by
  obtain ⟨a,b,h,hk⟩ := IsFractionRing.div_surjective (Polynomial F) k
  have hb := nonZeroDivisors.ne_zero h
  obtain ⟨S,hs⟩ := inverse_left hb
  refine ⟨S * left F a,a,b,hb,(div_eq_iff (jnz hb)).mp hk,?_⟩
  have he : Tiny (left F b * S - 1) := tiny_remainder hb (by
    rw [sub_mul,mul_assoc,hs,mul_one,one_mul,sub_self])
  rw [← mul_assoc]
  simpa only [sub_mul,one_mul] using tiny_mul he (left F a)

theorem rep_left (a : Polynomial F) : Rep (j F a) (left F a) := by
  refine ⟨a,1,one_ne_zero,by rw [map_one,mul_one],?_⟩
  rw [map_one,one_mul,sub_self]
  exact tiny_zero

theorem rep_zero : Rep (0 : Kt F) (0 : Oper F) := by
  simpa only [map_zero] using rep_left (0 : Polynomial F)

theorem rep_one : Rep (1 : Kt F) (1 : Oper F) := by
  simpa only [map_one] using rep_left (1 : Polynomial F)

#print axioms jin
#print axioms jnz
#print axioms inverse_left
#print axioms tiny_cancel
#print axioms tiny_remainder
#print axioms lift_exists
#print axioms rep_left
#print axioms rep_zero
#print axioms rep_one

end WeightProof.Pole
