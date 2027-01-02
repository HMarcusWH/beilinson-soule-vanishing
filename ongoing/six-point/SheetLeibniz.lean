import SheetSigned

/-!
A primitive source gives the tensor derivation law without hypotheses on the other weights.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Copies

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases




open WeightProof.ConfigK

open WeightProof.Horn
variable {S : Type} [Group S] [Fintype S]


open PolyRep

theorem primitive_tensor (hd : 0 < d) (x : Prim G d)
    (f : G →* Single F n) (g : G →* Single F m) :
    symbol (tens f g) x.val =
      (n:ℚ) • symbol g x.val + (m:ℚ) • symbol f x.val := by
  let c := (kronGL F n m).comp (MonoidHom.prodMap f g)
  have he := congrArg (symbol c) (mem_prim.mp x.property)
  rw [map_sub,map_sub,map_zero,symbol_comp,symbol_comp,symbol_comp] at he
  have hl : c.comp (MonoidHom.inl G G) = tens f (1 : G →* Single F m) := by
    refine MonoidHom.ext fun y => ?_
    change kronGL F n m (f y,g 1) = kronGL F n m (f y,1)
    rw [map_one]
  have hr : c.comp (MonoidHom.inr G G) = tens (1 : G →* Single F n) g := by
    refine MonoidHom.ext fun y => ?_
    change kronGL F n m (f 1,g y) = kronGL F n m (1,g y)
    rw [map_one]
  rw [hl,hr] at he
  change symbol (tens f g) x.val - bil x.val f (1 : G →* Single F m) -
    bil x.val (1 : G →* Single F n) g = 0 at he
  rw [bil_symm x.val 1,bil_trivial hd,bil_trivial hd] at he
  rw [← sub_eq_zero,add_comm,← sub_sub]
  exact he

theorem primitive_detect (hd : 0 < d) (x : Prim G d) (q : ℕ)
    (f : G →* Single F n) (g : G →* Single F m) :
    detect q (tens f g) x.val =
      (n:ℚ) • detect q g x.val + (m:ℚ) • detect q f x.val := by
  simp only [detect_apply,primitive_tensor hd,map_add,map_smul]

theorem primitive_wedge (hd : 0 < d) (x : Prim G d) (q : ℕ)
    (f : G →* Single F n) :
    detect q (exterior f) x.val = ((n:ℚ) - (2:ℚ)^q / 2) • detect q f x.val := by
  have hh := pick_psi q (symbol f x.val)
  rw [symbol_psi hd,map_sub,map_smul] at hh
  change detect q (tens f f) x.val - (2:ℚ) • detect q (exterior f) x.val =
    (2:ℚ)^q • detect q f x.val at hh
  rw [primitive_detect hd x] at hh
  suffices he : (2:ℚ) • (detect q (exterior f) x.val -
      ((n:ℚ) - (2:ℚ)^q / 2) • detect q f x.val) = 0 from
    sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (by norm_num))
  calc
    _ = (2:ℚ)^q • detect q f x.val -
        ((n:ℚ) • detect q f x.val + (n:ℚ) • detect q f x.val -
         (2:ℚ) • detect q (exterior f) x.val) := by module
    _ = 0 := by rw [hh,sub_self]

#print axioms primitive_tensor
#print axioms primitive_detect
#print axioms primitive_wedge

end WeightProof.Copies
