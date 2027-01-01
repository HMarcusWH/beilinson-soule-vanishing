import SheetMatch

/-!
The normalized chain class depends only on the sheet permutations and the translating group elements.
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

theorem compare_maps {U : Subgroup G} {c : Chain G} (hc : c ∈ Degree G (d+1))
    (hr : raw c ∈ rel (U : Set G)) (f g : G → H)
    (hu : ∀ a ∈ U, ∃ t, (∀ x, f (x*a) = f x*t) ∧ (∀ x, g (x*a) = g x*t)) :
    Slat.N (send f c) - Slat.N (send g c) ∈ Boundary H (d+1) := by
  have he : Slat.N (prism g f (raw c)) = 0 := by
    refine annihilate (Slat.N.comp (prism g f)) ?_ hr
    intro a ha z
    obtain ⟨b,hb,hb'⟩ := hu a ha
    rw [LinearMap.comp_apply,shift,prism_natural g f (· * a) (· * b) hb' hb,N_send]
    rfl
  refine ⟨Slat.N (prism g f c),N_graded (prism_mem _ _ hc),?_⟩
  rw [bd_N,bd_eq,prism_boundary,map_sub,map_sub,he,sub_zero]

def glued (x : S → Fin (d+2) → G) (z : S → Fin (d+2) → H) :
    S → Fin (d+2) → G × H := fun s i => (x s i,z s i)

omit [Fintype S] in
theorem match_glued {u : Fin (d+2) → H} {z w : S → Fin (d+2) → H}
    (h : Match a t x y) (h' : Match a u z w) :
    Match a (fun i => (t i,u i)) (glued x z) (glued y w) :=
  fun i s j => Prod.ext (h i s j) (h' i s j)

theorem same_class {z w : S → Fin (d+2) → G}
    (h : Match a t x y) (h' : Match a t z w) :
    delta x y - delta z w ∈ Boundary G (d+1) := by
  have hr := cover_relative (matched_cover (U := (Slat.diag G).range) (match_glued h h')
    (fun i => ⟨t i,rfl⟩))
  have he := compare_maps (delta_degree _ _) hr Prod.fst Prod.snd
    (by rintro _ ⟨u,rfl⟩; exact ⟨u,fun _ => rfl,fun _ => rfl⟩)
  rw [map_sub (send Prod.fst),map_sub (send Prod.snd),sheets_map,sheets_map,
    sheets_map,sheets_map] at he
  exact he

#print axioms compare_maps
#print axioms match_glued
#print axioms same_class

end WeightProof.Copies
