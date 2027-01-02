import EdgeLine

/-!
A spare coordinate suffices to realize ordinary symbols on a special group in every nontop weight.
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

def inside (F : Type) [Field F] (n d w : ℕ) :=
  LinearMap.range (detect (d := d) w (SGroup F n).subtype)

theorem det_join (f : G →* Single F n) (g : G →* Single F m) (a : G) :
    GeneralLinearGroup.det (join f g a) =
      GeneralLinearGroup.det (f a) * GeneralLinearGroup.det (g a) := by
  apply Units.ext
  change ((fromBlocks (f a).val 0 0 (g a).val).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm).det = (f a).val.det * (g a).val.det
  rw [det_submatrix_equiv_self,det_fromBlocks_zero₂₁]

theorem corrected_special (f : G →* Single F n) :
    Special (join f (line (inverseDet f))) := by
  intro g
  rw [det_join]
  have he : GeneralLinearGroup.det (line (inverseDet f) g) = (GeneralLinearGroup.det (f g))⁻¹ := by
    apply Units.ext
    rw [GeneralLinearGroup.val_det_apply,det_fin_one,line_entry]
    rfl
  rw [he,mul_inv_cancel]

theorem pad_special (u : n ≤ m) {f : G →* Single F n} (hf : Special f) :
    Special ((SquareGL.pad F u).comp f) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  intro g
  rw [MonoidHom.comp_apply,SquareGL.pad_add]
  change GeneralLinearGroup.det (join f (1 : G →* Single F k) g) = 1
  rw [det_join,hf,MonoidHom.one_apply,map_one,one_mul]

theorem inside_special {f : G →* Single F n} (hf : Special f) (x : Hom G d) :
    detect w f x ∈ inside F n d w := by
  let g : G →* SGroup F n := f.codRestrict _ hf
  exact ⟨fwd d g x,detect_comp ..⟩

theorem smaller (hd : 0 < d) (hw : w ≠ d) (hn : n < m)
    (f : G →* Single F n) (x : Hom G d) : detect w f x ∈ inside F m d w := by
  have he := inside_special (w := w) (pad_special (show n+1 ≤ m from hn)
    (corrected_special f)) x
  rwa [detect_pad,detect_join hd,line_vanish hd hw,add_zero] at he

#print axioms det_join
#print axioms corrected_special
#print axioms pad_special
#print axioms inside_special
#print axioms smaller

end WeightProof.BoundaryDegree
