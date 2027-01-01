import PoleEdge

/-!
All degree-d line symbols have weight d, including symbols on nonprimitive classes.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.BoundaryDegree

open PolyRep Stable WeightProof.Integral WeightProof.Grid WeightProof.Polar
variable {F : Type} [Field F]


variable {G H : Type} [Group G] [Group H] {d w n m p q : ℕ}

open WeightProof.OneCycle WeightProof.Frame WeightProof.Newton Matrix

theorem power_fwd {A : Type} [CommGroup A] (x : Hom A d) :
    fwd d (Grid.square A) x = (2:ℚ)^d • x := by
  obtain ⟨y,rfl⟩ := cl_surj d x
  rw [fwd_cl,← map_smul,← sub_eq_zero,← map_sub,cl_zero]
  exact square_scales _ _ _ y.property

theorem scalar_square (F : Type) [Field F] :
    tens (line (MonoidHom.id Fˣ)) (line (MonoidHom.id Fˣ)) =
      (line (MonoidHom.id Fˣ)).comp (Grid.square Fˣ) := by
  refine MonoidHom.ext fun a => Units.ext ?_
  ext i j
  obtain ⟨i,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finProdFinEquiv.surjective j
  rw [tens_entry,line_entry,line_entry,MonoidHom.comp_apply,line_entry]
  rfl

theorem no_wedge (f : G →* Single F 1) : exterior f = 1 := by
  refine MonoidHom.ext fun a => Units.ext ?_
  ext i j
  have : wedgeRank 1 = 0 := by decide
  exact False.elim (by have := i.isLt; omega)

theorem scalar_weight (hd : 0 < d) (x : Hom Fˣ d) :
    Integral.psi F d (symbol (line (MonoidHom.id Fˣ)) x) =
      (2:ℚ)^d • symbol (line (MonoidHom.id Fˣ)) x := by
  rw [symbol_psi hd,scalar_square,no_wedge,← symbol_comp,power_fwd,map_smul,
    symbol_apply 1,fwd_one hd,LinearMap.zero_apply,map_zero,map_zero,smul_zero,sub_zero]

theorem line_weight (hd : 0 < d) (χ : G →* Fˣ) (x : Hom G d) :
    Integral.psi F d (symbol (line χ) x) = (2:ℚ)^d • symbol (line χ) x := by
  have h := scalar_weight hd (fwd d χ x)
  rw [symbol_comp] at h
  exact h

theorem line_vanish (hd : 0 < d) (hw : w ≠ d) (χ : G →* Fˣ) (x : Hom G d) :
    detect w (line χ) x = 0 :=
  pick_kills (line_weight hd χ x) hw.symm

theorem rank_one_vanish (hd : 0 < d) (hw : w ≠ d) (f : G →* Single F 1) (x : Hom G d) :
    detect w f x = 0 := by
  have hf : f = line (GeneralLinearGroup.det.comp f) := by
    refine MonoidHom.ext fun a => Units.ext ?_
    ext i j
    rw [line_entry,MonoidHom.comp_apply,GeneralLinearGroup.val_det_apply,det_fin_one,
      Subsingleton.elim i 0,Subsingleton.elim j 0]
  rw [hf,line_vanish hd hw]

#print axioms power_fwd
#print axioms scalar_square
#print axioms no_wedge
#print axioms scalar_weight
#print axioms line_weight
#print axioms line_vanish
#print axioms rank_one_vanish

end WeightProof.BoundaryDegree
