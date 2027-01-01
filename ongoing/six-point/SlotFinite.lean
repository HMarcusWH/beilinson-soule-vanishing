import SlotCut

/-!
Finite-rank operators form an ideal in the ring of all endomorphisms.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Socket

variable {R : Type} [Ring R]

open WeightProof.Pass

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]


variable {W U : Type} [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]

def Tiny (f : V →ₗ[F] W) := f.range.FG

theorem tiny_iff {f : V →ₗ[F] W} : Tiny f ↔ Module.Finite F f.range :=
  Module.Finite.iff_fg.symm

theorem tiny_zero : Tiny (0 : V →ₗ[F] W) := by
  rw [Tiny,LinearMap.range_zero]
  exact Submodule.fg_bot

theorem tiny_add {x y : V →ₗ[F] W} (hx : Tiny x) (hy : Tiny y) : Tiny (x+y) :=
  Submodule.FG.of_le (Submodule.FG.sup hx hy) (LinearMap.range_add_le _ _)

theorem tiny_neg {x : V →ₗ[F] W} (hx : Tiny x) : Tiny (-x) := by
  rwa [Tiny,LinearMap.range_neg]

theorem tiny_sub {x y : V →ₗ[F] W} (hx : Tiny x) (hy : Tiny y) : Tiny (x-y) :=
  sub_eq_add_neg x y ▸ tiny_add hx (tiny_neg hy)

theorem tiny_post {x : V →ₗ[F] W} (y : W →ₗ[F] U) (hx : Tiny x) : Tiny (y.comp x) := by
  rw [Tiny,LinearMap.range_comp]
  exact Submodule.FG.map y hx

theorem tiny_pre {y : W →ₗ[F] U} (hy : Tiny y) (x : V →ₗ[F] W) : Tiny (y.comp x) :=
  Submodule.FG.of_le hy (LinearMap.range_comp_le_range _ _)

theorem tiny_mul {x : Module.End F V} (hx : Tiny x) (y : Module.End F V) : Tiny (x*y) :=
  tiny_pre hx y

theorem mul_tiny (x : Module.End F V) {y : Module.End F V} (hy : Tiny y) : Tiny (x*y) :=
  tiny_post x hy

theorem tiny_dom [Module.Finite F V] (f : V →ₗ[F] W) : Tiny f :=
  tiny_iff.mpr (Module.Finite.of_surjective f.rangeRestrict (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict f)))

theorem tiny_cod [Module.Finite F W] (f : V →ₗ[F] W) : Tiny f :=
  Submodule.FG.of_le Module.Finite.fg_top le_top

theorem tiny_sum {ι : Type} {g : ι → V →ₗ[F] W} (S : Finset ι)
    (h : ∀ i ∈ S, Tiny (g i)) : Tiny (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact tiny_zero
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact tiny_add (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

#print axioms tiny_iff
#print axioms tiny_zero
#print axioms tiny_add
#print axioms tiny_neg
#print axioms tiny_sub
#print axioms tiny_post
#print axioms tiny_pre
#print axioms tiny_mul
#print axioms mul_tiny
#print axioms tiny_dom
#print axioms tiny_cod
#print axioms tiny_sum

end WeightProof.Socket
