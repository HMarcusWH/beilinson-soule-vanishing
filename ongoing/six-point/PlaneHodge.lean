import PlaneLevi
import PolarTwist

/-!
The exterior square of a three-dimensional representation is its determinant twist of the contragredient. Each of the nine cofactor identities is checked over the coefficient field.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Plane

open WeightProof.Frame WeightProof.Rays WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 3} {d q : ℕ}

open PolyRep Stable

def omitIndex : Fin 3 → WedgeIndex 3 :=
  ![⟨(1,2),by decide⟩,⟨(0,2),by decide⟩,⟨(0,1),by decide⟩]

theorem omit_bijective : Function.Bijective omitIndex := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  rintro ⟨⟨i,j⟩,h⟩
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim ((by decide : ¬ _) h)
    | exact ⟨0,rfl⟩
    | exact ⟨1,rfl⟩
    | exact ⟨2,rfl⟩

def orient (F : Type) [Field F] : Vec F 3 := ![1,-1,1]

theorem orient_sq (F : Type) [Field F] :
    Matrix.diagonal (orient F) * Matrix.diagonal (orient F) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    fin_cases i <;> simp [orient]
  simp [h]

def signs (F : Type) [Field F] : Single F 3 :=
  ⟨_,_,orient_sq F,orient_sq F⟩

def cofactor (F : Type) [Field F] : Single F 3 →* Single F 3 :=
  twist GeneralLinearGroup.det (dual F)

theorem cofactor_entry (g : Single F 3) (i j : Fin 3) :
    (cofactor F g).val i j = g.val.adjugate j i := by
  have he : g.val.adjugate = g.val.det • (g⁻¹).val := by
    calc
      _ = ((g⁻¹).val * g.val) * g.val.adjugate := by rw [Units.inv_mul,one_mul]
      _ = _ := by rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  rw [cofactor,twist_entry,he,Matrix.smul_apply,smul_eq_mul]
  rfl

def oriented (F : Type) [Field F] : Single F 3 →* Single F 3 :=
  (MulAut.conj (signs F)).toMonoidHom.comp (cofactor F)

theorem oriented_entry (g : Single F 3) (i j : Fin 3) :
    (oriented F g).val i j = orient F i * g.val.adjugate j i * orient F j := by
  change (Matrix.diagonal (orient F) * (cofactor F g).val * Matrix.diagonal (orient F)) i j = _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,cofactor_entry]

theorem wedge_perm (F : Type) [Field F] :
    Permuted (oriented F) (exterior (MonoidHom.id (Single F 3))) := by
  refine ⟨(Equiv.ofBijective omitIndex omit_bijective).trans (wedgeEquiv 3),?_⟩
  intro g i j
  change (exterior (MonoidHom.id _) g).val (wedgeEquiv 3 (omitIndex i))
    (wedgeEquiv 3 (omitIndex j)) = _
  rw [exterior_entry,oriented_entry,Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp [omitIndex,orient] <;> ring

theorem dual_detect (hd : 4 ≤ d) (x : Hom (Single F 3) d) :
    detect 2 (dual F) x = detect 2 (MonoidHom.id _) x := by
  have hs := noSplit (earlier_two F) hd
  have he : detect (d := d) 2 (cofactor F) = detect 2 (oriented F) := by
    apply detect_conj (signs F)
    intro a
    change signs F * cofactor F a = signs F * cofactor F a * (signs F)⁻¹ * signs F
    rw [inv_mul_cancel_right]
  rw [← detect_twist (by omega) (by decide : 1 < 2) hs GeneralLinearGroup.det (dual F) x]
  change detect 2 (cofactor F) x = _
  rw [he,detect_perm (wedge_perm F),detect_wedge (by omega) hs]
  norm_num

#print axioms omit_bijective
#print axioms orient_sq
#print axioms cofactor_entry
#print axioms oriented_entry
#print axioms wedge_perm
#print axioms dual_detect

end WeightProof.Plane
