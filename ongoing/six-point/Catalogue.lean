import RibbonClimb
import GridGenerate
import PolarSpectrum

/-!
Natural operations with a list of linear representations, trivial on a trivial slot.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Catalogue

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}


structure Port (F G : Type) [Field F] [Group G] where
  dim : ℕ
  code : G →* Single F dim

def read (u : H →* G) (a : Port F G) : Port F H := ⟨a.dim,a.code.comp u⟩

def copy (a : Port F G) : Port F G := ⟨a.dim+a.dim,(Polar.twice F a.dim).comp a.code⟩

theorem read_id (a : Port F G) : read (MonoidHom.id G) a = a := rfl
theorem read_read (u : H →* G) (v : J →* H) (a : Port F G) :
    read v (read u a) = read (u.comp v) a := rfl
theorem copy_read (u : H →* G) (a : Port F G) :
    copy (read u a) = read u (copy a) := rfl

theorem list_id (L : List (Port F G)) :
    L.map (read (MonoidHom.id G)) = L := by simp [show read (MonoidHom.id G) = (id : Port F G → _) from rfl]

theorem list_read (u : H →* G) (v : J →* H) (L : List (Port F G)) :
    (L.map (read u)).map (read v) = L.map (read (u.comp v)) := by
  rw [List.map_map];rfl

theorem list_copy (u : H →* G) (L : List (Port F G)) :
    (L.map (read u)).map copy = (L.map copy).map (read u) := by
  rw [List.map_map,List.map_map];rfl

def gate (F : Type) [Field F] (n : ℕ) : Port F (Single F n) := ⟨n,MonoidHom.id _⟩

structure Family (F : Type) [Field F] (T : V →ₗ[ℚ] V) (d : ℕ) where
  run {G : Type} [Group G] (L : List (Port F G)) : Hom G d →ₗ[ℚ] V
  change {G H : Type} [Group G] [Group H] (L : List (Port F G)) (u : H →* G) (x : Hom H d) :
    run L (fwd d u x) = run (L.map (read u)) x
  repeatAll {G : Type} [Group G] (L : List (Port F G)) (x : Hom G d) :
    T (run L x) = run (L.map copy) x
  erase {G : Type} [Group G] (P L : List (Port F G)) (n : ℕ) (x : Hom G d) :
    run (P ++ ⟨n,1⟩::L) x = 0
  pad {G : Type} [Group G] (P L : List (Port F G)) {n m : ℕ} (u : n ≤ m)
    (a : G →* Single F n) (x : Hom G d) :
    run (P ++ ⟨m,(SquareGL.pad F u).comp a⟩::L) x = run (P ++ ⟨n,a⟩::L) x

#print axioms read_id
#print axioms read_read
#print axioms copy_read
#print axioms list_id
#print axioms list_read
#print axioms list_copy

end WeightProof.Catalogue
