import PaintEval

/-!
Reading an equivariant cochain by successive insertions and bar coboundaries. Horizontal and vertical coboundaries give identical readings on a cycle.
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

def reading (B : Design G V) (b : V) : List V → Row G V → Form G
  | [],h => paint B b h []
  | a::A,h => reading B b A (up (paint B a h))

theorem reading_sub (B : Design G V) (b : V) (A : List V) (g h : Row G V) (x : Chain G) :
    reading B b A (g-h) x = reading B b A g x - reading B b A h x := by
  induction A generalizing g h with
  | nil => rw [reading,paint_sub];rfl
  | cons a A ih => rw [reading,paint_sub,up_sub,ih];rfl

theorem read_zero (B : Design G V) (b : V) (A : List V) (x : Chain G) :
    reading B b A 0 x = 0 := by
  have hh := reading_sub B b A 0 0 x
  rwa [sub_self,sub_self] at hh

theorem read_empty (B : Design G V) (b : V) (h : Row G V) (x : Chain G) :
    reading B b [] (faces h) x = h [] x := by
  rw [reading,paint_faces,Pi.sub_apply,faces,sub_zero]

theorem read_boundary (hz : z ∈ Cycle G d) (hn : Natural B h) (a b : V) (A : List V) :
    reading B b (a::A) (faces h) z = reading B b A (up h) z := by
  induction A generalizing h a with
  | nil =>
    rw [reading.eq_2 B b (faces h),paint_faces,up_sub,up_faces,reading_sub,read_empty,up_apply]
    have hg : Global (paint B a h []) := fun u x => paint_natural a hn u [] x
    have hh := global_N hg (raw z)
    rw [← bd_eq,show bd z = 0 from hz.2,map_zero] at hh
    rw [← hh,sub_zero]
  | cons t A ih =>
    rw [reading.eq_2 B b (faces h),paint_faces,up_sub,up_faces,reading_sub,ih (up_natural (paint_natural a hn)),
      up_twice,read_zero,sub_zero]

theorem read_initial (B : Design G V) (b : V) (f : Form G) (x : Chain G) :
    reading B b [] (faces (initial f)) x = f x := by
  rw [read_empty,initial,ite_eq_left rfl]

#print axioms reading_sub
#print axioms read_zero
#print axioms read_empty
#print axioms read_boundary
#print axioms read_initial

end WeightProof.Frame
