import Catalogue

/-!
One slot and its stabilization. Crossing a class with a list of the remaining slots.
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


variable {T : V →ₗ[ℚ] V} {A : Family F T d}

def alone (A : Family F T d) : Space F d →ₗ[ℚ] V :=
  liftFull (fun n => A.run [gate F n]) (by
    intro n m h x
    rw [A.change]
    exact A.pad [] [] h (MonoidHom.id _) x)

theorem alone_apply (A : Family F T d) (x : Hom G d) (a : Port F G) :
    alone A (put a.dim (fwd d a.code x)) = A.run [a] x := by
  rw [alone,liftFull_apply,A.change]
  rfl

theorem alone_twice (A : Family F T d) (x : Space F d) :
    T (alone A x) = alone A (double F d x) := by
  obtain ⟨n,y,rfl⟩ := full_cover x
  rw [double_apply,alone,liftFull_apply,liftFull_apply,A.change,A.repeatAll]
  rfl

def split (a : Port F G) (L : List (Port F H)) : List (Port F (G × H)) :=
  read (MonoidHom.fst G H) a :: L.map (read (MonoidHom.snd G H))

variable {U : Type} [Group U]

theorem split_read (a : Port F G) (L : List (Port F H)) (u : J →* G) (v : U →* H) :
    (split a L).map (read (u.prodMap v)) = split (read u a) (L.map (read v)) := by
  rw [split,List.map_cons,list_read,split,list_read];rfl

theorem split_copy (a : Port F G) (L : List (Port F H)) :
    (split a L).map copy = split (copy a) (L.map copy) := by
  rw [split,List.map_cons,list_copy];rfl

theorem split_change (A : Family F T d) (a : Port F G) (L : List (Port F H))
    (e : p+q=d) (u : J →* G) (v : U →* H) (x : Hom J p) (y : Hom U q) :
    A.run (split a L) (cross e (fwd p u x) (fwd q v y)) =
      A.run (split (read u a) (L.map (read v))) (cross e x y) := by
  rw [← cross_fwd,A.change,split_read]

#print axioms alone_apply
#print axioms alone_twice
#print axioms split_read
#print axioms split_copy
#print axioms split_change

end WeightProof.Catalogue
