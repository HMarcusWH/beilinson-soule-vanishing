import ConstantChange

/-!
The stable primitive projection and formation of symbols commute with scalar extension.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Constants

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


variable (a : k →+* F)

theorem scalar_prim (x : K k d) :
    includePrim F d (Change.stable a d x) = scalar a d (includePrim k d x) := by
  obtain ⟨n,_,y,rfl⟩ := Stable.cover 0 x
  rw [Change.on_ι,prim_apply,prim_apply,scalar_apply]
  rfl

theorem scalar_project (hd : 0 < d) (x : Space k d) :
    Polar.project F d (scalar a d x) = Change.stable a d (Polar.project k d x) := by
  apply prim_injective
  rw [scalar_prim,project_spec hd,project_spec hd,first,first,isolate_map _ (scalar_double a)]

theorem scalar_symbol (hd : 0 < d) (f : G →* Single k n) (x : Hom G d) :
    symbol ((SquareGL.map a n).comp f) x = Change.stable a d (symbol f x) := by
  rw [symbol_apply,symbol_apply,← scalar_project a hd,scalar_apply,fwd_fwd]

theorem scalar_weight (hd : 0 < d) (f : G →* Single k n) (x : Hom G d) (q : ℕ) :
    isolate (Integral.psi F d) q d (symbol ((SquareGL.map a n).comp f) x) =
    Change.stable a d (isolate (Integral.psi k d) q d (symbol f x)) := by
  rw [scalar_symbol a hd,isolate_map _ (fun z => (Change.on_psi a z).symm)]

theorem scalar_zero (hd : 0 < d) (h : Vanishes k q d)
    (f : G →* Single k n) (x : Hom G d) :
    detect q ((SquareGL.map a n).comp f) x = 0 := by
  obtain ⟨l,hl⟩ := adams_band (symbol f x)
  have he := (pick_iff (w := q) hl).mpr (vanish_on h (isolate_image hl q))
  obtain ⟨y,hy⟩ := (pick_zero _).mp he
  rw [detect_apply,scalar_symbol a hd,← hy,map_sub,map_smul,Change.on_psi,
    map_sub,map_smul,pick_psi,sub_self]

#print axioms scalar_prim
#print axioms scalar_project
#print axioms scalar_symbol
#print axioms scalar_weight
#print axioms scalar_zero

end WeightProof.Constants
