import BasesEnd

/-!
Realize a compatible stable functional on one full, unnormalized slot.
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


def tube (F : Type) [Field F] (n : ℕ) : Equipment F n 1 →* Single F n := shaft F n 0

def thread (F : Type) [Field F] (n : ℕ) : Single F n →* Equipment F n 1 where
  toFun x _ := x
  map_one' := rfl
  map_mul' _ _ := rfl

theorem tube_raise (F : Type) [Field F] (h : n ≤ m) :
    (tube F m).comp (raiseGear F 1 h) = (SquareGL.pad F h).comp (tube F n) := rfl

theorem bundle_one (F : Type) [Field F] (n : ℕ) :
    bundle F n 1 = [⟨n,tube F n⟩] := by simp [bundle,List.ofFn_succ,tube]

def observe (l : Space F d →ₗ[ℚ] ℚ) (n : ℕ) :
    Hom (Equipment F n 1) d →ₗ[ℚ] ℚ := l.comp (induced (tube F n))

theorem observe_push (l : Space F d →ₗ[ℚ] ℚ) (h : n ≤ m) (x : Hom (Equipment F n 1) d) :
    observe l m (fwd d (raiseGear F 1 h) x) = observe l n x := by
  simp only [observe,induced,LinearMap.comp_apply,fwd_fwd,tube_raise]
  rw [← fwd_fwd,full_pad]

theorem realize_ordinary (l : Space F d →ₗ[ℚ] ℚ) :
    ∃ b : Maps (Disc F d), Strict b 1 ∧ up F d b = 0 ∧
      ∀ n (x : Slat.Cycle (Equipment F n 1) d),
        lin (value (bundle F n 1) b) x.val = observe l n (cl d x) := by
  choose v hv _ hc hz using fun n => genuine (observe l n)
  obtain ⟨e⟩ := end_exists
  obtain ⟨b,hs,hb⟩ := assemble_exists d e (show NaturalEnd v from hv)
  have he : Integrals (d := d) v 0 := by
    intro n K _
    rw [hc]
    rfl
  refine ⟨b,hs,assemble_up e v (fun _ _ => rfl) he hs hb,fun n x => ?_⟩
  rw [eval_assemble b e v hb]
  apply e.same _ _ n
  intro m hm
  let y : Slat.Cycle (Equipment F m 1) d :=
    ⟨_,push_cycle (raiseGear F 1 hm) x.property⟩
  rw [high_map v hm,lin_pull]
  change lin (mix (gears F m 1) (v m)) y.val = _
  rw [lin_mix _ (hc m) (hv m) _ y.property.2,hz]
  exact (congrArg (observe l m) (fwd_cl d (raiseGear F 1 hm) x).symm).trans
    (observe_push l hm _)

#print axioms tube_raise
#print axioms bundle_one
#print axioms observe_push
#print axioms realize_ordinary

end WeightProof.Bases
