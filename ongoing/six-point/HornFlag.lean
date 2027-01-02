import HornSurvivor
import FlagCover

/-!
An upper triangular finite-index subgroup supports only the top Adams weight, without lower-weight hypotheses.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Horn

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open WeightProof.ConfigK

open WeightProof.Torus PolyRep

theorem square_fwd (A : Type) [CommGroup A] (x : Hom A d) :
    fwd d (Grid.square A) x = (2:ℚ)^d • x := by
  obtain ⟨z,rfl⟩ := cl_surj d x
  rw [← sub_eq_zero,fwd_cl,← map_smul,← map_sub,cl_zero]
  exact square_scales A d _ z.property

theorem axis_symbol {A : Type} [CommGroup A] (hd : 0 < d) (f : A →* Single F n)
    (hf : ∀ a, OnAxis (f a)) (x : Hom A d) :
    Integral.psi F d (symbol f x) = (2:ℚ)^d • symbol f x := by
  have hp : Permuted (join (f.comp (Grid.square A)) (join (exterior f) (exterior f)))
      (tens f f) := by
    refine ⟨Torus.perm n,fun a i j => ?_⟩
    change ((tensor n).gl F (f a)).val _ _ =
      (Torus.blocks F n (f (Grid.square A a),f a)).val _ _
    rw [show Grid.square A a = a*a from rfl,map_mul]
    exact permutes (hf a) i j
  rw [symbol_psi hd,← symbol_perm hp,symbol_join hd,symbol_join hd,
    ← symbol_comp,square_fwd,map_smul,two_smul,add_sub_cancel_right]

theorem flag_zero (hd : 0 < d) (hne : d ≠ q) (f : G →* Single F n)
    (h : Flag.Triangular f) (x : Hom G d) :
    detect q f x = 0 := by
  obtain ⟨k,u,b,g,hg,he⟩ := h
  obtain ⟨z,hz,hf⟩ := Flag.triangular_fwd hg
  let t := z.codRestrict (axis F k) (fun a => hz a)
  have hc : detect (d := d) q z = detect q g := by
    apply LinearMap.ext
    intro a
    rw [detect_apply,detect_apply,symbol_apply,symbol_apply,hf d]
  rw [← detect_pad u,detect_conj b he,← hc,
    show z = (axis F k).subtype.comp t from MonoidHom.ext fun _ => rfl,
    ← detect_comp,detect_apply]
  exact pick_kills (axis_symbol hd _ (fun a => a.prop) _) hne

theorem tracks_flag [Infinite F] {U : Subgroup (Single F n)} {a b : ListAt F n (d+1)}
    (h : Tracks U a b) (hne : d+1 ≠ q)
    (L : Subgroup U) [L.FiniteIndex] (hb : Flag.Triangular (U.subtype.comp L.subtype)) :
    ¬ Fails q ⟨n,a,b⟩ := by
  intro hf
  obtain ⟨t,he,_⟩ := covered_detect h hf L
  exact he (flag_zero (by omega) hne _ hb _)

#print axioms square_fwd
#print axioms axis_symbol
#print axioms flag_zero
#print axioms tracks_flag

end WeightProof.Horn
