import RankTop

/-!
Insert one row at a specified color. The formula is an exact horizontal homotopy on unrestricted cochains.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {B : Design G V} {h g : Row G V} {L : List V} {f : Form G}

variable {S : Finset G} {A : List V} {a b : V} {z : Chain G}

def paint (B : Design G V) (a : V) (g : Row G V) : Row G V :=
  insertMark B (LinearMap.proj a) g

theorem paint_one (B : Design G V) (a : V) (h : Row G V) (L : List V) (s : Slat G) :
    paint B a h L (one s) = h (B.act s.head a::L) (one s) := by
  rw [paint,insert_one]
  rfl

theorem paint_natural (a : V) (hn : Natural B h) : Natural B (paint B a h) :=
  natural_insert _ hn

def up (h : Row G V) : Row G V := fun L => (h L).comp raw

omit [Group G] in
theorem up_apply (h : Row G V) (L : List V) (x : Chain G) : up h L x = h L (raw x) := rfl

theorem up_natural (hn : Natural B h) : Natural B (up h) := by
  intro u K x
  rw [up_apply,shift,raw_send]
  exact hn u K (raw x)

omit [Group G] in
theorem up_zero (V G : Type) : up (0 : Row G V) = 0 := by
  funext K
  exact LinearMap.ext fun _ => rfl

omit [Group G] in
theorem up_sub (h g : Row G V) : up (h-g) = up h - up g := rfl

omit [Group G] in
theorem up_twice (g : Row G V) : up (up g) = 0 := by
  funext K
  apply LinearMap.ext
  intro x
  rw [up_apply,up_apply,raw_raw,map_zero]
  rfl

omit [Group G] in
theorem up_faces (h : Row G V) : up (faces h) = faces (up h) := by
  funext K
  apply LinearMap.ext
  intro x
  rw [up_apply,faces_at,faces_at]
  rfl

theorem paint_sub (B : Design G V) (a : V) (g h : Row G V) :
    paint B a (g-h) = paint B a g - paint B a h := by
  funext K
  apply LinearMap.ext
  intro x
  rw [expand x]
  simp only [map_sum,map_smul,Pi.sub_apply,LinearMap.sub_apply,paint_one,smul_sub,
    Finset.sum_sub_distrib]

theorem paint_faces (B : Design G V) (a : V) (h : Row G V) :
    paint B a (faces h) = h - faces (paint B a h) := by
  funext K
  apply LinearMap.ext
  intro x
  rw [expand x,map_sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul,map_smul,paint_one,Pi.sub_apply,LinearMap.sub_apply,faces_at,faces_at,faces]
  simp only [paint_one]

#print axioms paint_one
#print axioms paint_natural
#print axioms up_apply
#print axioms up_natural
#print axioms up_zero
#print axioms up_sub
#print axioms up_twice
#print axioms up_faces
#print axioms paint_sub
#print axioms paint_faces

end WeightProof.Frame
