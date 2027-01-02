import FibreCover
import PolarTest
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
Adjoining an nth root of a scalar character along a finite-kernel
surjection. Its degree need not be prime to the characteristic.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


open WeightProof.Fibre

def rootGroup (χ : G →* Fˣ) (n : ℕ) : Subgroup (G × Fˣ) where
  carrier := {u | u.2^n = χ u.1}
  one_mem' := by change (1 : Fˣ)^n = χ 1;rw [one_pow,map_one]
  mul_mem' := by
    intro a b (ha : a.2^n = χ a.1) (hb : b.2^n = χ b.1)
    change (a.2*b.2)^n = χ (a.1*b.1)
    rw [mul_pow,ha,hb,map_mul]
  inv_mem' := by
    intro a (ha : a.2^n = χ a.1)
    change a.2⁻¹^n = χ a.1⁻¹
    rw [inv_pow,ha,map_inv]

def baseMap (χ : G →* Fˣ) (n : ℕ) : rootGroup χ n →* G :=
  (MonoidHom.fst G Fˣ).comp (rootGroup χ n).subtype

def rootMap (χ : G →* Fˣ) (n : ℕ) : rootGroup χ n →* Fˣ :=
  (MonoidHom.snd G Fˣ).comp (rootGroup χ n).subtype

theorem root_pow (χ : G →* Fˣ) (n : ℕ) (u : rootGroup χ n) :
    rootMap χ n u ^ n = χ (baseMap χ n u) := u.property

theorem base_finite (χ : G →* Fˣ) (hn : 0 < n) :
    Finite (baseMap χ n).ker := by
  have : NeZero n := ⟨hn.ne'⟩
  let f : (baseMap χ n).ker → rootsOfUnity n F := fun u =>
    ⟨rootMap χ n u.val,(mem_rootsOfUnity _ _).mpr (by
      rw [root_pow,show baseMap χ n u.val = 1 from u.property,map_one])⟩
  refine Finite.of_injective f ?_
  intro u v e
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact (show baseMap χ n u.val = 1 from u.property).trans
      (show baseMap χ n v.val = 1 from v.property).symm
  exact congrArg (fun t : rootsOfUnity n F => t.val) e

theorem root_unit [IsAlgClosed F] (a : Fˣ) (hn : 0 < n) : ∃ t : Fˣ, t^n = a := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a.val hn
  have h : z ≠ 0 := by
    intro e
    rw [e,zero_pow hn.ne'] at hz
    exact a.ne_zero hz.symm
  exact ⟨Units.mk0 z h,Units.ext (by rw [Units.val_pow_eq_pow_val];exact hz)⟩

theorem base_surjective [IsAlgClosed F] (χ : G →* Fˣ) (hn : 0 < n) :
    Function.Surjective (baseMap χ n) := by
  intro a
  obtain ⟨z,hz⟩ := root_unit (χ a) hn
  exact ⟨⟨(a,z),hz⟩,rfl⟩

theorem base_cover [IsAlgClosed F] (χ : G →* Fˣ) (hn : 0 < n) :
    Cover (baseMap χ n) := by
  have := base_finite χ hn
  exact cover_onto (base_surjective χ hn)

#print axioms root_pow
#print axioms base_finite
#print axioms root_unit
#print axioms base_surjective
#print axioms base_cover

end WeightProof.Polar
