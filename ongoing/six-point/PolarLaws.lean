import PolarDouble
import PolarReduced

/-! Intertwining for the two doubling operators. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}

open Grid

theorem double_cross (e : p+q=d) (x : Space F p) (y : Space F q) :
    bothDouble F d (both F e x y) = both F e (double F p x) (double F q y) := by
  obtain ⟨n,a,b,rfl,rfl⟩ := common x y
  rw [both_apply,bothDouble_apply,double_apply,double_apply,both_apply,twicePair,cross_fwd]

theorem double_reduced (x : Space F d) :
    bothDouble F d (reduced F d x) = reduced F d (double F d x) := by
  obtain ⟨n,x,rfl⟩ := full_cover x
  rw [reduced_apply,bothDouble_apply,double_apply,reduced_apply,delta_fwd]
  rfl

theorem induced_comp (f : H →* Single F n) (g : G →* H) (x : Hom G d) :
    induced f (fwd d g x) = induced (f.comp g) x := by
  rw [induced,LinearMap.comp_apply,fwd_fwd]
  rfl

theorem induced_pad (h : n ≤ m) (f : G →* Single F n) :
    induced (d := d) ((SquareGL.pad F h).comp f) = induced f := by
  refine LinearMap.ext fun x => ?_
  rw [induced,LinearMap.comp_apply,← fwd_fwd,full_pad]
  rfl

theorem induced_left (f : G →* Single F n) :
    induced (d := d) (join f (1 : G →* Single F m)) = induced f := by
  have he : join f (1 : G →* Single F m) =
      (SquareGL.pad F (Nat.le_add_right n m)).comp f :=
    MonoidHom.ext fun a => (SquareGL.pad_add (f a) m).symm
  rw [he,induced_pad]

theorem induced_right (f : G →* Single F n) :
    induced (d := d) (join (1 : G →* Single F m) f) = induced f := by
  rw [perm_induced (perm_swap ..),induced_left]

theorem induced_id (x : Level F d n) :
    induced (MonoidHom.id _) x = put n x := by rw [induced,LinearMap.comp_apply,fwd_id]

theorem merge_induced (f : G →* Single F n) (g : G →* Single F n) (x : Hom G d) :
    merge F d (pairAt n (fwd d (f.prod g) x)) = induced (join f g) x := by
  rw [merge_apply,fwd_fwd]
  rfl

theorem merge_diag (x : Level F d n) :
    merge F d (pairAt n (fwd d (diag _) x)) = double F d (put n x) := by
  have he : (SquareGL.block F n n).comp (diag (Single F n)) = twice F n :=
    MonoidHom.ext fun _ => rfl
  rw [merge_apply,double_apply,fwd_fwd,he]

theorem merge_left (x : Level F d n) :
    merge F d (pairAt n (fwd d (MonoidHom.inl (Single F n) (Single F n)) x)) = put n x := by
  have he : (SquareGL.block F n n).comp (MonoidHom.inl (Single F n) (Single F n)) =
      SquareGL.pad F (Nat.le_add_right n n) :=
    MonoidHom.ext fun a => (SquareGL.pad_add a n).symm
  rw [merge_apply,fwd_fwd,he,full_pad]

theorem merge_right (x : Level F d n) :
    merge F d (pairAt n (fwd d (MonoidHom.inr (Single F n) (Single F n)) x)) = put n x := by
  let i := MonoidHom.id (Single F n)
  let e : Single F n →* Single F n := 1
  have he : (SquareGL.block F n n).comp (MonoidHom.inr (Single F n) (Single F n)) = join e i :=
    MonoidHom.ext fun _ => rfl
  have hh : join i e = SquareGL.pad F (Nat.le_add_right n n) :=
    MonoidHom.ext fun a => (SquareGL.pad_add a n).symm
  rw [merge_apply,fwd_fwd,he,perm_fwd (perm_swap e i),hh,full_pad]

theorem merge_reduced (x : Space F d) :
    merge F d (reduced F d x) = double F d x - (2 : ℚ) • x := by
  obtain ⟨n,x,rfl⟩ := full_cover x
  rw [reduced_apply,delta,LinearMap.sub_apply,LinearMap.sub_apply,
    map_sub,map_sub,map_sub,map_sub,merge_diag,merge_left,merge_right,two_smul,sub_sub]

theorem double_primitive (x : K F d) :
    double F d (includePrim F d x) = (2 : ℚ) • includePrim F d x := by
  rw [← sub_eq_zero,← merge_reduced,reduced_zero,map_zero]

#print axioms double_cross
#print axioms double_reduced
#print axioms induced_comp
#print axioms induced_pad
#print axioms induced_left
#print axioms induced_right
#print axioms induced_id
#print axioms merge_induced
#print axioms merge_diag
#print axioms merge_left
#print axioms merge_right
#print axioms merge_reduced
#print axioms double_primitive

end WeightProof.Polar
