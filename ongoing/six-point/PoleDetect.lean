import PoleReflection

/-!
A finite-rank filling reflects to a finite stabilization, and the balanced shift detects ordinary stable input.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open PolyRep Stable
open Matrix WeightProof.Integral WeightProof.Polar

variable {m : ℕ}


variable {G B : Type} [Group G] [AddCommGroup B] [Module F B] {k d : ℕ}

open WeightProof.OneCycle

open WeightProof.Grid

theorem finite_reflect {u : G →* (Module.End F B)ˣ} (hu : ∀ g, Tiny ((u g).val-1))
    (p : Single F m →* G) (s : Port F (Fin m → F) B)
    (hp : ∀ g, (u (p g)).val = putAt s (convertGL F m g).val)
    (x : Hom (Single F m) d) (hx : fwd d p x = 0) : put m x = 0 := by
  obtain ⟨S,hS⟩ := restrict_zero x hx
  obtain ⟨k,H,hH,q,w,hq,hw⟩ := finite_compression hu p s hp S
  refine (full_ker x).mpr ⟨m+k,Nat.le_add_right _ _,?_⟩
  rw [← hw,← fwd_fwd,hS H hH q hq,map_zero]

theorem kernel_reflect (x : Hom (Single F m) d)
    (hx : fwd d (kernelMap F m) x = 0) : put m x = 0 := by
  let s := link (residuePort F m) (initial F (Full F m))
  refine finite_reflect (u := Socket.visible F (Full F m))
    (fun g => (rail_small.uniform g).2) (kernelMap F m) s ?_ x hx
  intro g
  change (extend (initial F (Full F m))
    (extend (residuePort F m) (convertGL F m g))).val = _
  rw [extend_link,extend_val]

theorem tandem_reflect [NeZero m] (hd : 0 < d) (x : Prim (Single F m) d)
    (hx : fwd (d+1) (tandem F m)
      (cross (show 1+d=d+1 by omega) (loop (time F)) x.val) = 0) : put m x.val = 0 :=
  kernel_reflect _ (tunnel_zero hd x hx)

#print axioms finite_reflect
#print axioms kernel_reflect
#print axioms tandem_reflect

end WeightProof.Pole
