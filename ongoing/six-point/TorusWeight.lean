import TorusEntries
import TorusCompare

/-!
The degree equals the Adams weight for primitive classes in the
image of a diagonal representation. No primitive lift is required.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable

namespace WeightProof.Torus

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}

open Integral

theorem block_left (x : Stage F d r) :
    Integral.value ((blocks F r).comp (MonoidHom.inl _ _)) x = ι r x := by
  have he : (blocks F r).comp (MonoidHom.inl _ _) =
      join (MonoidHom.id _) (1 : SquareGL F r →* SquareGL F (wedgeRank r + wedgeRank r)) := by
    apply MonoidHom.ext
    intro a
    simp [blocks,join]
    rw [show SquareGL.block F (wedgeRank r) (wedgeRank r) (1,1) = 1 from map_one _]
  rw [he,value_left,value_id]

theorem block_right (x : Stage F d r) :
    Integral.value ((blocks F r).comp (MonoidHom.inr _ _)) x = (2 : ℚ) • test (wedge r) x := by
  have he : (blocks F r).comp (MonoidHom.inr _ _) =
      join (1 : SquareGL F r →* SquareGL F r) (join ((wedge r).gl F) ((wedge r).gl F)) := by
    apply MonoidHom.ext
    intro a
    simp [blocks,join]
  rw [he,value_swap,value_left,value_join,two_smul]
  rfl

theorem torus_tensor {A : Type} [CommGroup A] (hd : 0 < d) (f : A →* SquareGL F r)
    (hf : ∀ a, OnAxis (f a)) (a : Hom A d) (x : Stage F d r) (hx : x.val = fwd d f a) :
    test (tensor r) x = (2 : ℚ)^d • ι r x + (2 : ℚ) • test (wedge r) x := by
  have he : ∀ b i j, ((tensor r).gl F (f b)).val (perm r i) (perm r j) =
      (blocks F r (f (Grid.square A b), f b)).val i j := by
    intro b i j
    rw [show Grid.square A b = b*b from rfl,map_mul]
    exact permutes (hf b) _ _
  have hh := scale_split (Grid.square_scales A) hd f ((tensor r).gl F) (blocks F r)
    (perm r) he a x hx
  rw [block_left,block_right] at hh
  exact hh

theorem torus_adams {A : Type} [CommGroup A] (hd : 0 < d) (f : A →* SquareGL F r)
    (hf : ∀ a, OnAxis (f a)) (a : Hom A d) (x : Stage F d r) (hx : x.val = fwd d f a) :
    Integral.psi F d (ι r x) = (2 : ℚ)^d • ι r x := by
  rw [Integral.psi_ι,Stable.square,LinearMap.sub_apply,LinearMap.smul_apply,
    torus_tensor hd f hf a x hx,add_sub_cancel_right]

theorem disjoint {x : K F d} (hd : Integral.psi F d x = (2 : ℚ)^d • x)
    (hq : Integral.psi F d x = (2 : ℚ)^q • x) (hne : q ≠ d) : x = 0 := by
  have ne : (2 : ℚ)^q - 2^d ≠ 0 :=
    sub_ne_zero.mpr ((pow_right_strictMono₀ (show (1:ℚ) < 2 by decide)).injective.ne hne)
  exact (smul_eq_zero.mp (show ((2 : ℚ)^q - 2^d) • x = 0 by
    rw [sub_smul,← hq,← hd,sub_self])).resolve_left ne

#print axioms block_left
#print axioms block_right
#print axioms torus_tensor
#print axioms torus_adams
#print axioms disjoint

end WeightProof.Torus
