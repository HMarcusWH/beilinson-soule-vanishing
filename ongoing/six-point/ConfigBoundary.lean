import ConfigForm

/-!
The rational chain complex of stable unordered signed bases with direct sum imposed in every degree.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.ConfigK

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


abbrev Chains (F : Type) [Field F] (d : ℕ) := Words (Disc F d)

def down (F : Type) [Field F] (d : ℕ) :
    Chains F (d+1) →ₗ[ℚ] Chains F d :=
  ∑ i : Fin (d+2), (-1:ℚ)^i.val • transport (select F i.succAbove)

theorem down_letter (a : Disc F (d+1)) :
    down F d (letter a) =
      ∑ i : Fin (d+2), (-1:ℚ)^i.val • letter (select F i.succAbove a) := by
  simp only [down,LinearMap.sum_apply,LinearMap.smul_apply,transport_letter]

theorem dual_down (l : Chains F d →ₗ[ℚ] ℚ) :
    single (l.comp (down F d)) = up F d (single l) := by
  ext L
  by_cases hl : L.length = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
    rw [Bases.up_apply]
    simp [single,down_letter]
  rw [(single_row _).1 L hl,(up_preserve _ (single_row l)).1 _ hl]

theorem down_down (x : Chains F (d+2)) : down F d (down F (d+1) x) = 0 := by
  apply by_functionals
  intro l
  have he : (l.comp (down F d)).comp (down F (d+1)) = 0 := by
    apply single_inj
    rw [dual_down,dual_down,up_up,single_zero]
  exact (DFunLike.congr_fun he x).trans (map_zero l).symm

def output (F : Type) [Field F] (d : ℕ) : Submodule ℚ (Chains F d) :=
  LinearMap.range (down F d)

abbrev Residue (F : Type) [Field F] (d : ℕ) := Chains F d ⧸ output F d

def lower (F : Type) [Field F] (d : ℕ) : Residue F (d+1) →ₗ[ℚ] Chains F d :=
  (output F (d+1)).liftQ (down F d) (by
    rintro _ ⟨x,rfl⟩
    exact down_down x)

def homology (F : Type) [Field F] (d : ℕ) : Submodule ℚ (Residue F (d+1)) :=
  LinearMap.ker (lower F d)

theorem zero_class (x : Chains F d) :
    (output F d).mkQ x = 0 ↔ ∃ z, down F d z = x := Submodule.Quotient.mk_eq_zero _

#print axioms down_letter
#print axioms dual_down
#print axioms down_down
#print axioms zero_class

end WeightProof.ConfigK
