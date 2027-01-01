import BasesEval

/-!
Padding and duplication act on evaluation in each slot.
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

def liftStretch (F : Type) [Field F] (p d : ℕ) : Z F p d →ₗ[ℚ] Z F p d :=
  ((stretch _).comp (Z F p d).subtype).codRestrict _ (fun x =>
    ⟨stretch_row _ x.property.1,by
      change up F d (stretch _ x.val) = 0
      rw [← up_equiv,(show up F d x.val = 0 from x.property.2),map_zero]⟩)

def transposeOp (F : Type) [Field F] (p d : ℕ) : Dual F p d →ₗ[ℚ] Dual F p d where
  toFun l := l.comp (liftStretch F p d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lin_map {A B : Type} (f : A → B) (h : List B → ℚ) (x : Chain A) :
    lin h (send f x) = lin (fun K => h (K.map f)) x := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [send_one,lin_one,lin_one,points_map]

theorem against_change (L : List (Port F G)) (v : H →* G) (x : Hom H d) :
    against p d L (fwd _ v x) = against p d (L.map (read v)) x := by
  obtain ⟨z,rfl⟩ := cl_surj d x
  apply LinearMap.ext
  intro b
  rw [fwd_cl,against_cl,against_cl]
  change lin _ (send v z.val) = _
  rw [lin_map]
  have he : (fun K => value L b.val (K.map v)) = value (L.map (read v)) b.val :=
    funext fun _ => by rw [value,value,List.length_map,display_change]
  rw [he]

theorem against_twice (L : List (Port F G)) (x : Hom G d) :
    transposeOp F p d (against p d L x) = against p d (L.map copy) x := by
  obtain ⟨z,rfl⟩ := cl_surj d x
  apply LinearMap.ext
  intro b
  change against p d L (cl d z) (liftStretch F p d b) = _
  rw [against_cl,against_cl]
  congr 2
  ext K
  rw [value,value,display_copy]
  rfl

theorem against_erase (P L : List (Port F G)) (n : ℕ) (x : Hom G d) :
    against p d (P ++ ⟨n,1⟩::L) x = 0 := by
  obtain ⟨z,rfl⟩ := cl_surj d x
  apply LinearMap.ext
  intro b
  rw [against_cl]
  have hv : value (P ++ ⟨n,1⟩::L) b.val = 0 := by
    ext K
    rw [value]
    split
    · apply b.property.1.2
      rw [display,List.map_append,List.map_cons]
      apply List.mem_append.mpr
      exact .inr (List.mem_cons.mpr (.inl (row_trivial _).symm))
    rfl
  rw [hv,expand z.val,map_sum]
  exact Finset.sum_eq_zero fun _ _ => by rw [map_smul,lin_one]; exact smul_zero _

theorem against_pad (P L : List (Port F G)) (h : n ≤ m) (a : G →* Single F n) (x : Hom G d) :
    against p d (P ++ ⟨m,(SquareGL.pad F h).comp a⟩::L) x =
      against p d (P ++ ⟨n,a⟩::L) x := by
  obtain ⟨z,rfl⟩ := cl_surj d x
  apply LinearMap.ext
  intro b
  rw [against_cl,against_cl]
  congr 2
  ext K
  rw [value,value,display,display,List.map_append,List.map_append,List.map_cons,List.map_cons,
    show expose d K (⟨m,(SquareGL.pad F h).comp a⟩ : Port F G) =
      expose d K ⟨n,a⟩ from row_pad (a ∘ atFin d K) h]

#print axioms lin_map
#print axioms against_change
#print axioms against_twice
#print axioms against_erase
#print axioms against_pad

end WeightProof.Bases
