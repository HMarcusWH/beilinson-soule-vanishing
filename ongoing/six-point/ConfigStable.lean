import ConfigChain

/-!
Stabilizing the map to configurations and evaluating it by cocycles.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.ConfigK

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


theorem encode_push (u : H →* G) (a : Port F G) (x : Chain H) :
    encode d a (push u x) = encode d (read u a) x := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [push_one,encode_one,encode_one,cellOf,cellOf,points_map,len_map]
  have he : expose d ((LinearBar.points s).map u) a =
      expose d (LinearBar.points s) (read u a) := by
    rw [expose,atFin_map];rfl
  rw [he]

theorem encode_pad (u : n ≤ m) (f : G →* Single F n) (x : Chain G) :
    encode d (⟨m,(SquareGL.pad F u).comp f⟩ : Port F G) x = encode d ⟨n,f⟩ x := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [encode_one,encode_one,cellOf,cellOf,
    show expose d (LinearBar.points s) (⟨m,(SquareGL.pad F u).comp f⟩ : Port F G) =
      expose d (LinearBar.points s) ⟨n,f⟩ from row_pad _ u]

theorem encode_fwd (u : H →* G) (a : Port F G) (x : Hom H d) :
    encodeHom d a (fwd d u x) = encodeHom d (read u a) x := by
  obtain ⟨y,rfl⟩ := cl_surj d x
  rw [fwd_cl,encodeHom_cl,encodeHom_cl]
  exact congrArg (output F d).mkQ (encode_push u a y.val)

def realizeSpace (F : Type) [Field F] (d : ℕ) : Space F d →ₗ[ℚ] Residue F d :=
  liftFull (fun n => encodeHom d (gate F n)) (by
    intro n m h x
    rw [encode_fwd]
    obtain ⟨y,rfl⟩ := cl_surj _ x
    exact congrArg (output F d).mkQ (encode_pad h (MonoidHom.id _) y.val))

theorem realize_put (x : Level F d n) :
    realizeSpace F d (put n x) = encodeHom d (gate F n) x := liftFull_apply _ _ _

theorem realize_induced (x : Hom G d) (a : G →* Single F n) :
    realizeSpace F d (put n (fwd d a x)) = encodeHom d ⟨n,a⟩ x := by
  rw [realize_put,encode_fwd];rfl

theorem realize_closed (x : Space F (d+1)) :
    realizeSpace F (d+1) x ∈ homology F d := by
  obtain ⟨n,y,rfl⟩ := full_cover x
  rw [realize_put]
  exact encode_closed _ _

#print axioms encode_push
#print axioms encode_pad
#print axioms encode_fwd
#print axioms realize_put
#print axioms realize_induced
#print axioms realize_closed

end WeightProof.ConfigK
