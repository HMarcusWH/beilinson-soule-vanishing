import HornLarge

/-!
Matrix-independent matching of two lists of labelled sheets with a uniform change of origin on each face.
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


def Match (p : Fin (d+2) → S) (t : Fin (d+2) → G)
    (x y : S → Fin (d+2) → G) : Prop :=
  ∀ i s j, y (s * p i) (i.succAbove j) = x s (i.succAbove j) * t i

def delta (x y : S → Fin (d+2) → G) : Chain G := Slat.N (sheets x - sheets y)

variable {a : Fin (d+2) → S} {t : Fin (d+2) → G} {x y : S → Fin (d+2) → G}

omit [Fintype S] in
theorem matched_cover {U : Subgroup G} (h : Match a t x y) (hu : ∀ i, t i ∈ U) :
    Cover U x y := fun i =>
  ⟨Equiv.mulRight (a i),fun s => ⟨t i,hu i,fun j => h i s j⟩⟩

omit [Group S] [Group G] in
theorem delta_degree (x y : S → Fin (d+2) → G) :
    sheets x - sheets y ∈ Degree G (d+1) :=
  Submodule.sub_mem _ (sheets_degree x) (sheets_degree y)

theorem delta_cycle (h : Match a t x y) : delta x y ∈ Slat.Cycle G (d+1) := by
  refine ⟨N_graded (delta_degree x y),?_⟩
  change bd (Slat.N (sheets x - sheets y)) = 0
  rw [bd_N,bd_eq]
  exact annihilate Slat.N (fun a _ z => N_send z a)
    (cover_relative (matched_cover (U := ⊤) h fun _ => trivial))

omit [Group S] [Group G] [Group H] in
theorem sheets_map (f : G → H) (x : S → Fin (d+1) → G) :
    send f (sheets x) = sheets (fun s => f ∘ x s) := by
  simp only [sheets,map_sum,liftSheet,← atom_map,List.map_ofFn]

omit [Group S] in
theorem delta_map (f : G →* H) (x y : S → Fin (d+2) → G) :
    push f (delta x y) = delta (fun s => f ∘ x s) (fun s => f ∘ y s) := by
  rw [delta,← N_push]
  change Slat.N (send f (sheets x - sheets y)) = _
  rw [map_sub,sheets_map,sheets_map];rfl

#print axioms matched_cover
#print axioms delta_degree
#print axioms delta_cycle
#print axioms sheets_map
#print axioms delta_map

end WeightProof.Copies
