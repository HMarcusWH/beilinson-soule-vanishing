import HornShifts
import PolarTest
import PolarFinite

/-!
Every common subgroup supplying the face changes carries the entire class, with a support bound.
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

variable {U : Subgroup (Single F n)} {a b : ListAt F n (d+1)}

def volume (F : Type) [Field F] (n d : ℕ) := Fintype.card (Labels F n d)

theorem volume_pos (F : Type) [Field F] (n d : ℕ) : 0 < volume F n d :=
  Fintype.card_pos

theorem tracks_class (h : Tracks U a b) :
    ∃ z : Slat.Cycle U (d+1), z.val.support.card ≤ 2 * volume F n (d+1) ∧
      (volume F n (d+1) : ℚ) • (output F (d+1)).mkQ (letter (row a) - letter (row b)) =
        (comparison F d (symbol U.subtype (cl _ z))).val := by
  obtain ⟨v,hv⟩ := signed_cover h
  obtain ⟨z,hz,he⟩ := cover_class (MonoidHom.id _) hv
  rw [read_signed,read_signed,← smul_sub,map_smul,MonoidHom.id_comp] at he
  exact ⟨z,hz,he⟩

theorem tracks_paired (h : Tracks U a b) : Paired a b := by
  obtain ⟨v,h⟩ := h
  intro i
  obtain ⟨t,_,e⟩ := h i
  exact ⟨t*v,e⟩

theorem subdivide (U : Subgroup (Single F n)) (x : Hom U (d+1))
    (h : (volume F n (d+1) : ℚ) • (output F (d+1)).mkQ (letter (row a) - letter (row b)) =
        (comparison F d (symbol U.subtype x)).val)
    (q : ℕ) :
    (volume F n (d+1) : ℚ) • (output F (d+1)).mkQ (chain (sieve ⟨n,a,b⟩ q (d+1))) =
      denominator q (d+1) •
      (comparison F d (isolate (Integral.psi F (d+1)) q (d+1) (symbol U.subtype x))).val := by
  rw [sieve_value,smul_comm,← map_smul]
  change (volume F n (d+1) : ℚ) • (output F (d+1)).mkQ (chain ⟨n,a,b⟩) = _ at h
  rw [h,residue_isolate]

#print axioms volume_pos
#print axioms tracks_class
#print axioms tracks_paired
#print axioms subdivide

end WeightProof.Horn
