import FrameAxes

/-!
A linear involution exchanges the extra row with a prescribed multiple of a coordinate vector while fixing the complementary hyperplane.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Matrix Module WeightProof.Polar

variable {F : Type} [Field F] {m : ℕ}


def reflectRow (v : Vec F n) (i : Fin n) : Vec F n →ₗ[F] Vec F n where
  toFun x := x - (x i / v i) • (v + v i • axis F i)
  map_add' x y := by
    simp only [Pi.add_apply,add_div,add_smul]
    abel
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sub,smul_smul,mul_div_assoc]

theorem reflect_index (v : Vec F n) (i : Fin n) (hi : v i ≠ 0) (x : Vec F n) :
    reflectRow v i x i = -x i := by
  change x i - (x i / v i) * (v i + v i * axis F i i) = _
  rw [axis_entry,Matrix.one_apply,ite_eq_left_iff.mpr (by simp),mul_one,
    mul_add,div_mul_cancel₀ _ hi]
  abel

theorem reflects (v : Vec F n) (i : Fin n) (hi : v i ≠ 0) :
    ∃ a : Single F n, rowAct a v = -v i • axis F i ∧
      rowAct a (-v i • axis F i) = v ∧ ∀ x, x i = 0 → rowAct a x = x := by
  let r := reflectRow v i
  have inv : Function.Involutive r := by
    intro x
    change r x - (reflectRow v i x i / v i) • (v + v i • axis F i) = x
    rw [reflect_index v i hi,neg_div,neg_smul]
    change x - _ - -_ = x
    abel
  have hv : r v = -v i • axis F i := by
    change v - (v i / v i) • (v + v i • axis F i) = _
    rw [div_self hi,one_smul,neg_smul]
    abel
  let e : Vec F n ≃ₗ[F] Vec F n := { r with invFun := r, left_inv := inv, right_inv := inv }
  obtain ⟨a,ha⟩ := rows_unit e
  have h (x) : rowAct a x = r x := ha x
  refine ⟨a,(h v).trans hv,?_,?_⟩
  · rw [h,← hv,inv v]
  · intro x hx
    rw [h]
    change x - (x i / v i) • _ = x
    rw [hx,zero_div,zero_smul,sub_zero]

#print axioms reflect_index
#print axioms reflects

end WeightProof.Frame
