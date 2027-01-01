import ConstantPeel

/-!
Naturality under scalar extension for the ordinary stable space and its doubling operator.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Constants

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


variable (a : k →+* F)

theorem map_join (f : G →* Single k n) (g : G →* Single k m) :
    (SquareGL.map a (n+m)).comp (join f g) =
      join ((SquareGL.map a n).comp f) ((SquareGL.map a m).comp g) :=
  MonoidHom.ext fun t => SquareGL.map_block a (f t,g t)

theorem map_tiles (k' l' : ℕ) (u : k' ≤ l') (x : Level k d k') :
    induced (SquareGL.map a l') (fwd d (SquareGL.pad k u) x) =
    induced (SquareGL.map a k') x := by
  rw [induced,LinearMap.comp_apply,fwd_fwd,Change.padding,← fwd_fwd,full_pad]
  rfl

def scalar (d : ℕ) : Space k d →ₗ[ℚ] Space F d :=
  liftFull (fun i => induced (SquareGL.map a i)) (map_tiles a)

theorem scalar_apply (x : Level k d n) :
    scalar a d (put n x) = put n (fwd d (SquareGL.map a n) x) := by
  rw [scalar,liftFull_apply]
  rfl

theorem scalar_twice (n : ℕ) :
    (SquareGL.map a (n+n)).comp (twice k n) =
      (twice F n).comp (SquareGL.map a n) := by
  rw [twice,map_join]
  rfl

theorem scalar_double (x : Space k d) :
    double F d (scalar a d x) = scalar a d (double k d x) := by
  obtain ⟨n,y,rfl⟩ := full_cover x
  rw [scalar_apply,double_apply,double_apply,scalar_apply,fwd_fwd,fwd_fwd,scalar_twice]

#print axioms map_join
#print axioms map_tiles
#print axioms scalar_apply
#print axioms scalar_twice
#print axioms scalar_double

end WeightProof.Constants
