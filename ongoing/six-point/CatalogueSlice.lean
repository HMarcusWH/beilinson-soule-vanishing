import CatalogueSlot

/-!
Varying a distinguished input gives a map on stable ordinary homology.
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

def strand (A : Family F T d) (e : p+q=d) (L : List (Port F H)) (n : ℕ) :
    Level F p n →ₗ[ℚ] Hom H q →ₗ[ℚ] V where
  toFun x := (A.run (split (gate F n) L)).comp (cross e x)
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

def slice (A : Family F T d) (e : p+q=d) (L : List (Port F H)) :
    Space F p →ₗ[ℚ] Hom H q →ₗ[ℚ] V :=
  liftFull (strand A e L) (by
    intro n m h x
    apply LinearMap.ext
    intro z
    have ht := split_change A (gate F m) L e (SquareGL.pad F h) (MonoidHom.id H) x z
    rw [fwd_id,list_id] at ht
    have hu := A.pad [] (L.map (read (MonoidHom.snd (Single F n) H))) h
      (MonoidHom.fst (Single F n) H) (cross e x z)
    exact ht.trans hu)

theorem slice_apply (A : Family F T d) (e : p+q=d) (L : List (Port F H))
    (x : Hom (Single F n) p) (z : Hom H q) :
    slice A e L (put n x) z = A.run (split (gate F n) L) (cross e x z) := by
  rw [slice,liftFull_apply];rfl

theorem slice_change (A : Family F T d) (e : p+q=d) (L : List (Port F H))
    (u : G →* H) (x : Space F p) (z : Hom G q) :
    slice A e L x (fwd _ u z) = slice A e (L.map (read u)) x z := by
  obtain ⟨n,y,rfl⟩ := full_cover x
  have ht := split_change A (gate F n) L e (MonoidHom.id _) u y z
  rw [fwd_id] at ht
  rw [slice_apply,slice_apply]
  exact ht

theorem slice_copy (A : Family F T d) (e : p+q=d) (L : List (Port F H))
    (x : Space F p) (z : Hom H q) :
    T (slice A e L x z) = slice A e (L.map copy) (double F p x) z := by
  obtain ⟨n,y,rfl⟩ := full_cover x
  have ht := split_change A (gate F (n+n)) (L.map copy) e (Polar.twice F n) (MonoidHom.id H) y z
  rw [fwd_id,list_id] at ht
  rw [slice_apply,double_apply,slice_apply,A.repeatAll,split_copy]
  exact ht.symm

#print axioms slice_apply
#print axioms slice_change
#print axioms slice_copy

end WeightProof.Catalogue
