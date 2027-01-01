import FrameMean
import GridPower

/-!
A common positive translate for finitely many elements in a group completion.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.LinearBar

variable {M N G H : Type} [CommMonoid M] [CommMonoid N] [CommGroup G] [CommGroup H]
    {p q d j : ℕ}


structure Fraction (ι : M →* G) : Prop where
  cover (g : G) : ∃ a b : M, g * ι b = ι a
  erase {x y : M} : ι x = ι y → ∃ z, z * x = z * y

abbrev Completion (M : Type) [CommMonoid M] := (Localization (⊤ : Submonoid M))ˣ

def unitMap (M : Type) [CommMonoid M] : M →* Completion M where
  toFun x := ((Localization.monoidOf (⊤ : Submonoid M)).map_units ⟨x,by trivial⟩).unit
  map_one' := Units.ext (map_one (Localization.monoidOf (⊤ : Submonoid M)))
  map_mul' x y := Units.ext (map_mul (Localization.monoidOf (⊤ : Submonoid M)) x y)

theorem fraction_unit (M : Type) [CommMonoid M] : Fraction (unitMap M) where
  cover g := by
    obtain ⟨⟨a,b⟩,h⟩ := (Localization.monoidOf (⊤ : Submonoid M)).surj g.val
    exact ⟨a,b,Units.ext h⟩
  erase h := by
    obtain ⟨a,ha⟩ := (Localization.monoidOf (⊤ : Submonoid M)).eq_iff_exists.mp
      (congrArg Units.val h)
    exact ⟨a,ha⟩

variable {ι : M →* G}

theorem finite_cover (h : Fraction ι) (S : Finset G) :
    ∃ b : M, ∀ g ∈ S, ∃ a : M, ι b * g = ι a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert g S _ ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨a,c,hc⟩ := h.cover g
    refine ⟨b*c,fun t ht => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.mp ht with rfl|hs
    · exact ⟨b*a,by rw [map_mul, mul_assoc, mul_comm (ι c),hc]⟩
    obtain ⟨u,hu⟩ := hb t hs
    exact ⟨c*u,by rw [map_mul,mul_comm (ι b), mul_assoc,hu]⟩

theorem finite_equal (h : Fraction ι) {U : Type} (S : Finset U) (x y : U → M)
    (he : ∀ t ∈ S, ι (x t) = ι (y t)) :
    ∃ z : M, ∀ t ∈ S, z * x t = z * y t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨b,hb⟩ := ih fun t ht => he t (Finset.mem_insert_of_mem ht)
    obtain ⟨c,hc⟩ := h.erase (he a (Finset.mem_insert_self _ _))
    refine ⟨b*c,fun t ht => ?_⟩
    rcases Finset.mem_insert.mp ht with rfl|hs
    · rw [mul_assoc,hc,mul_assoc]
    rw [mul_comm b,mul_assoc,hb t hs,mul_assoc]

#print axioms fraction_unit
#print axioms finite_cover
#print axioms finite_equal

end WeightProof.LinearBar
