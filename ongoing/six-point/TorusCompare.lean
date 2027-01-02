import GridTwist
import Tensor

/-!
Comparison in stable primitives when only the images of a homology
class are primitive. The permutation argument follows
WeightProof.Integral.value_equiv.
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

open Matrix Integral

theorem compare_images (f : G →* SquareGL F n) (g : G →* SquareGL F m)
    (e : Fin n ≃ Fin m) (h : ∀ a i j, (g a).val (e i) (e j) = (f a).val i j)
    (a : Hom G d) (x : Stage F d n) (y : Stage F d m)
    (hx : x.val = fwd d f a) (hy : y.val = fwd d g a) : ι n x = ι m y := by
  have t := Fintype.card_congr e
  rw [Fintype.card_fin,Fintype.card_fin] at t
  subst m
  let P := (1 : Mat F n).submatrix e.symm id
  let Q := (1 : Mat F n).submatrix id e.symm
  have hpq : P * Q = 1 := by
    ext i j
    simp [P,Q,mul_apply,one_apply]
  have hqp : Q * P = 1 := by
    simp [Q,P,submatrix_mul_equiv]
  let b : SquareGL F n := ⟨P,Q,hpq,hqp⟩
  have hb (a) : b * f a = g a * b := by
    apply Units.ext
    change P * (f a).val = (g a).val * P
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    simp [P,mul_apply,one_apply,h,Equiv.symm_apply_eq]
  apply congrArg (ι n)
  apply Subtype.ext
  rw [hx,hy,fwd_conj _ _ b hb]

theorem twisted_images {σ : G →* G} (hs : ∀ i, Grid.Scales σ i) (hd : 0 < d)
    (f : G →* SquareGL F r) (u : SquareGL F r × SquareGL F r →* SquareGL F n)
    (a : Hom G d) (x : Stage F d r) (hx : x.val = fwd d f a) :
    ((2 : ℚ)^d • pfwd d (u.comp (MonoidHom.inl _ _)) x +
        pfwd d (u.comp (MonoidHom.inr _ _)) x : Stage F d n).val =
      fwd d (u.comp ((f.comp σ).prod f)) a := by
  obtain ⟨z,rfl⟩ := cl_surj d a
  have hp : push f z.val ∈ Primitive _ d :=
    (prim_cl (pushCycle d f z)).mp (hx ▸ x.property : fwd d f (cl d z) ∈ Prim _ d)
  have he := Grid.twisted_additivity hs hd z.property hp u
  change (2 : ℚ)^d • fwd d (u.comp (MonoidHom.inl _ _)) x.val +
    fwd d (u.comp (MonoidHom.inr _ _)) x.val = _
  rw [hx,eq_comm,← sub_eq_zero,← sub_sub,fwd_cl,fwd_cl,fwd_cl,fwd_cl,
    ← map_smul,← map_sub,← map_sub,cl_zero]
  exact he

theorem scale_split {σ : G →* G} (hs : ∀ i, Grid.Scales σ i) (hd : 0 < d)
    (f : G →* SquareGL F r) (g : SquareGL F r →* SquareGL F m)
    (u : SquareGL F r × SquareGL F r →* SquareGL F n)
    (e : Fin n ≃ Fin m) (h : ∀ a i j,
      (g (f a)).val (e i) (e j) = (u (f (σ a),f a)).val i j)
    (a : Hom G d) (x : Stage F d r) (hx : x.val = fwd d f a) :
    value g x = (2 : ℚ)^d • value (u.comp (MonoidHom.inl _ _)) x +
      value (u.comp (MonoidHom.inr _ _)) x := by
  unfold Integral.value
  rw [← map_smul,← map_add]
  symm
  apply compare_images (u.comp ((f.comp σ).prod f)) (g.comp f) e h a
  · exact twisted_images hs hd f u a x hx
  · rw [coe_pfwd,hx,fwd_fwd]

#print axioms compare_images
#print axioms twisted_images
#print axioms scale_split

end WeightProof.Torus
