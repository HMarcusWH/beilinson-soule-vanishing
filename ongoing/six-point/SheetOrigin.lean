import SheetPrimitive

/-!
Retraction of a uniformly matched pair to any subgroup containing all its face translations.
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

theorem retraction {U : Subgroup G} (h : Match a t x y) (hu : ∀ i, t i ∈ U) :
    ∃ z : Slat.Cycle U (d+1), cl _ z ∈ Prim U (d+1) ∧
      z.val.support.card ≤ 2 * Fintype.card S ∧
      delta x y - push U.subtype z.val ∈ Boundary G (d+1) := by
  obtain ⟨r,hr⟩ := transport_retraction U
  let X := fun s => r ∘ x s
  let Y := fun s => r ∘ y s
  let v (i) : U := ⟨t i,hu i⟩
  have he : Match a v X Y := by
    intro i s j
    rw [show Y (s * a i) _ = r (y (s * a i) (i.succAbove j)) from rfl,h i s j]
    exact hr _ (v i)
  have he' : Match a t (fun s => U.subtype ∘ X s) (fun s => U.subtype ∘ Y s) :=
    fun i s j => congrArg Subtype.val (he i s j)
  refine ⟨⟨_,delta_cycle he⟩,(prim_cl _).mpr (primitive he),delta_bound X Y,?_⟩
  change delta x y - push U.subtype (delta X Y) ∈ _
  rw [delta_map]
  exact same_class h he'

theorem primitive_origin {U : Subgroup G} (h : Match a t x y) (hu : ∀ i, t i ∈ U)
    (f : G →* Single F n) :
    ∃ z : Slat.Cycle U (d+1), cl _ z ∈ Prim U (d+1) ∧
      z.val.support.card ≤ 2 * Fintype.card S ∧
      (output F (d+1)).mkQ (reading f x - reading f y) =
        (comparison F d (symbol (f.comp U.subtype) (cl _ z))).val := by
  obtain ⟨z,hz,hb,he⟩ := retraction h hu
  refine ⟨z,hz,hb,?_⟩
  have eq := encode_relation (⟨n,f⟩ : Port F G) he
  rw [delta,encode_normal,encode_push,map_sub] at eq
  simp only [sheets,map_sum,encode_lift] at eq
  rw [comparison_symbol]
  exact eq

#print axioms retraction
#print axioms primitive_origin

end WeightProof.Copies
