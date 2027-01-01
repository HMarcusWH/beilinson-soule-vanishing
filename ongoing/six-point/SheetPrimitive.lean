import SheetAverage

/-!
The two lists define a primitive cycle already in the group that supplies the face identifications.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Copies

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases




open WeightProof.ConfigK

open WeightProof.Horn
variable {S : Type} [Group S] [Fintype S]


variable {a : Fin (d+2) → S} {t : Fin (d+2) → G} {x y : S → Fin (d+2) → G}

theorem primitive (h : Match a t x y) : delta x y ∈ Primitive G (d+1) := by
  apply (primitive_iff (delta_cycle h)).mpr
  let l := (Boundary (G × G) (d+1)).mkQ
  have hl : Boundary (G × G) (d+1) ≤ LinearMap.ker l :=
    fun _ hx => (Submodule.Quotient.mk_eq_zero _).mpr hx
  have he := split_axes l hl h
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change l _ = 0
  rw [mixed,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_sub,delta_map,delta_map,delta_map]
  change l (delta (glued x x) (glued y y)) -
      l (delta (glued x (fun _ => 1)) (glued y (fun _ => 1))) -
      l (delta (glued (fun _ => 1) x) (glued (fun _ => 1) y)) = 0
  rw [evaluate,evaluate,evaluate,sub_sub,sub_eq_zero]
  exact he

omit [Group S] in
theorem delta_bound (x y : S → Fin (d+2) → G) :
    (delta x y).support.card ≤ 2 * Fintype.card S := by
  refine (map_bound core _).trans ((sub_bound _ _).trans ?_)
  rw [two_mul]
  exact Nat.add_le_add (sheets_bound x) (sheets_bound y)

#print axioms primitive
#print axioms delta_bound

end WeightProof.Copies
