import BasesOrdinary

/-!
The one-slot pairing with stable general linear homology is onto and reflects exactness.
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


def sampler (F : Type) [Field F] (d : ℕ) : Space F d →ₗ[ℚ] Dual F 1 d :=
  alone (response F 1 d)

theorem sample_at (a : Port F G) (x : Hom G d) :
    sampler F d (put a.dim (fwd d a.code x)) = against 1 d [a] x :=
  alone_apply (response F 1 d) x a

theorem sample_tube (x : Hom (Equipment F n 1) d) :
    sampler F d (put n (fwd d (tube F n) x)) = against 1 d (bundle F n 1) x := by
  rw [bundle_one]
  exact sample_at ⟨_,_⟩ x

theorem sample_gate (x : Level F d n) :
    sampler F d (put n x) = against 1 d [gate F n] x := by
  have he := sample_at (gate F n) x
  change sampler F d (put n (fwd d (MonoidHom.id _) x)) = _ at he
  rwa [fwd_id] at he

theorem trivial_fwd (hd : 0 < d) (x : Hom G d) : fwd d (1 : G →* H) x = 0 := by
  obtain ⟨z,rfl⟩ := cl_surj d x
  rw [fwd_cl,cl_zero]
  exact push_trivial hd z.property

theorem exclude_one (a : Port F G) (b : Maps (Disc F d)) :
    value [a] (exclude b) = value [a] b - value [⟨a.dim,1⟩] b := by
  ext K
  rw [Pi.sub_apply,value,value,value]
  split
  · have he : expose d K (⟨a.dim,1⟩ : Port F G) = 1 := row_trivial a.dim
    simp only [display,List.map_cons,he]
    rfl
  exact (sub_self _).symm

theorem realize_reduced (hd : 0 < d) (l : Space F d →ₗ[ℚ] ℚ) :
    ∃ b : Z F 1 d, ∀ x, sampler F d x b = l x := by
  obtain ⟨b,hs,hb,he⟩ := realize_ordinary l
  let f : Z F 1 d := ⟨exclude b,⟨exclude_strict hs,exclude_clean b⟩,by
    change up F d (exclude b) = 0
    rw [← exclude_up,hb]
    exact funext exclude_zero⟩
  have ht (n : ℕ) (x : Slat.Cycle (Equipment F n 1) d) :
      sampler F d (put n (fwd d (tube F n) (cl d x))) f =
        l (put n (fwd d (tube F n) (cl d x))) := by
    rw [sample_tube,against_cl]
    change lin (value _ (exclude b)) _ = observe l n (cl d x)
    have h := he n x
    rw [bundle_one] at h
    rw [bundle_one,exclude_one,lin_diff,LinearMap.sub_apply,h]
    have hz := congrArg (descend [⟨n,tube F n⟩] hb)
      (trivial_fwd (G := Equipment F n 1) (H := Equipment F n 1) hd (cl d x))
    rw [fwd_cl,descend_cl,map_zero] at hz
    change lin _ (send _ x.val) = 0 at hz
    rw [lin_map] at hz
    have hu : (fun K => value [⟨n,tube F n⟩] b (K.map (1 : Equipment F n 1 →* Equipment F n 1))) =
        value [⟨n,1⟩] b := by
      ext K
      rw [value,value,List.length_map,display_change]
      rfl
    rw [hu] at hz
    rw [hz,sub_zero]
  refine ⟨f,fun x => ?_⟩
  obtain ⟨n,z,rfl⟩ := full_cover x
  obtain ⟨a,ha⟩ := cl_surj d (fwd d (thread F n) z)
  have hh := ht n a
  rw [ha,fwd_fwd,show (tube F n).comp (thread F n) = MonoidHom.id _ from rfl,fwd_id] at hh
  exact hh

#print axioms sample_at
#print axioms sample_tube
#print axioms sample_gate
#print axioms trivial_fwd
#print axioms exclude_one
#print axioms realize_reduced

end WeightProof.Bases
