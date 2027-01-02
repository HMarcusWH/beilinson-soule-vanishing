import BasesOperations

/-!
The vertical projection of a normalized cochain on at least two slots pairs to zero with every group cycle.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Bases

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


variable {u : Maps (Disc F d)} {L : List (Port F G)}

def response (F : Type) [Field F] (p d : ℕ) :
    Family F (transposeOp F p d) d where
  run := against p d
  change := against_change
  repeatAll := against_twice
  erase := against_erase
  pad P L _ _ h := against_pad P L h

theorem transpose_isolate (v : Dual F p d) (f : Z F p d) (n : ℕ) :
    isolate (transposeOp F p d) 1 n v f = v (isolate (liftStretch F p d) 1 n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [isolate,isolate]
    split
    · exact ih f
    simp only [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.id_apply,map_smul,map_sub]
    change _ • (isolate (transposeOp F p d) 1 n v (liftStretch F p d f) -
      _ • isolate (transposeOp F p d) 1 n v f) = _
    have ht := isolate_map (liftStretch F p d) (S := liftStretch F p d) (T := liftStretch F p d)
      (fun x => rfl) 1 n f
    rw [ih,ih,ht]

theorem isolate_closed (h : up F d u = 0) : up F d (isolate (stretch _) 1 d u) = 0 := by
  rw [← isolate_map (up F d) up_equiv,h,map_zero]

theorem tests_zero (hd : 0 < d) (hu : u ∈ Ribbon.Row _ p) (hc : up F d u = 0)
    (L : List (Port F G)) (hl : 2 ≤ L.length) (x : Slat.Cycle G d) :
    lin (value L (isolate (stretch _) 1 d u)) x.val = 0 := by
  let f : Z F p d := ⟨u,hu,hc⟩
  have he : isolate (transposeOp F p d) 1 d (against p d L (cl d x)) = 0 :=
    mixed_zero (response F p d) hd L hl (cl d x)
  have hg := DFunLike.congr_fun he f
  rw [transpose_isolate,against_cl] at hg
  have hi := isolate_map (Z F p d).subtype (S := stretch _) (T := liftStretch F p d)
    (fun x => rfl) 1 d f
  change isolate (stretch _) 1 d u = (isolate (liftStretch F p d) 1 d f).val at hi
  rwa [hi]

#print axioms transpose_isolate
#print axioms isolate_closed
#print axioms tests_zero

end WeightProof.Bases
