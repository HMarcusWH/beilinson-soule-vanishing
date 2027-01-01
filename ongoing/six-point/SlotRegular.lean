import SlotFinite
import SlotGrow

/-!
Both finite block support and finite rank within it admit common local identities.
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


def Tight (f : Op F V) := Wide f ∧ Tiny f

theorem inverting (f : V →ₗ[F] V) :
    ∃ g : Module.End F V, f*g*f=f ∧ (Tiny f → Tiny g) := by
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  obtain ⟨q,hq⟩ := Submodule.exists_isCompl f.range
  refine ⟨s.comp (f.range.projectionOnto q hq),?_,fun h => ?_⟩
  · ext x
    have ha := LinearMap.congr_fun hs (f.rangeRestrict x)
    change f (s (f.range.projectionOnto q hq (f x))) = f x
    have hh : f.range.projectionOnto q hq (f x) = f.rangeRestrict x :=
      Subtype.ext (Submodule.projection_apply_of_mem_left hq (LinearMap.mem_range_self f x))
    rw [hh]
    exact congrArg Subtype.val ha
  · have := tiny_iff.mp h
    exact tiny_pre (tiny_dom s) _

theorem wide_inv (x : Op F V) (hx : Wide x) :
    ∃ y, Wide y ∧ x*y*x=x ∧ (Tiny x → Tiny y) := by
  obtain ⟨g,hg,hg'⟩ := inverting x
  obtain ⟨n,h,k⟩ := hx
  let e := cut F V n
  refine ⟨e*g*e,⟨n,?_,?_⟩,?_,fun ht => tiny_mul (mul_tiny e (hg' ht)) e⟩
  · change e * (e*g*e)=_
    rw [← mul_assoc,← mul_assoc,show e*e=e from cut_self _]
  · change e*g*e*e=_
    rw [mul_assoc,show e*e=e from cut_self _]
  · change e*x=x at h
    change x*e=x at k
    rw [← mul_assoc x,← mul_assoc x,k,mul_assoc _ e,h,hg]

theorem wide_local : Local (@Wide F V _ _ _) where
  zero := wide_zero
  add := wide_add
  sub := wide_sub
  mul := wide_mul
  inv := by
    intro x h
    obtain ⟨y,hy,e,_⟩ := wide_inv x h
    exact ⟨y,hy,e⟩

theorem tight_local : Local (@Tight F V _ _ _) where
  zero := ⟨wide_zero,tiny_zero⟩
  add := fun x y => ⟨wide_add x.1 y.1,tiny_add x.2 y.2⟩
  sub := fun x y => ⟨wide_sub x.1 y.1,tiny_sub x.2 y.2⟩
  mul := fun x y => ⟨wide_mul x.1 y.1,tiny_mul x.2 _⟩
  inv := by
    intro x h
    obtain ⟨y,hy,e,t⟩ := wide_inv x h.1
    exact ⟨y,⟨hy,t h.2⟩,e⟩

#print axioms inverting
#print axioms wide_inv
#print axioms wide_local
#print axioms tight_local

end WeightProof.Socket
