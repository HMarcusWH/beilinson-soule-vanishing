import RayCoordinates

/-!
A pair of distinct projective points can be normalized with determinant one over any field.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Rays

open WeightProof.Frame WeightProof.OneCycle WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 2} {k d : ℕ}

variable {A C : Label F}

theorem area_ne (hv : v ≠ 0) (hw : w ≠ 0) (he : lineOf v ≠ lineOf w) :
    w 0*v 1 - w 1*v 0 ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  have hh (j : Fin 2) : w i*v j = w j*v i := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact sub_eq_zero.mp h | exact (sub_eq_zero.mp h).symm
  have hx : (w i/v i) • v = w := by
    funext j
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,hh j,mul_div_cancel_right₀ _ hi]
  have hc : w i/v i ≠ 0 := fun h' => hw (by rw [← hx,h',zero_smul])
  exact he ((line_smul hc v).symm.trans (congrArg lineOf hx))

def fromDet (M : Mat F 2) (h : M.det = 1) : SGroup F 2 :=
  ⟨GeneralLinearGroup.mkOfDetNeZero M (by rw [h];exact one_ne_zero),
    Units.ext (show M.det = 1 from h)⟩

theorem sl_pair (ha : Point A) (hc : Point C) (he : A ≠ C) :
    ∃ g : SGroup F 2, turn g.val (pole F 1) = A ∧ turn g.val (pole F 0) = C := by
  obtain ⟨v,hv,rfl⟩ := ha
  obtain ⟨w,hw,rfl⟩ := hc
  let D := w 0*v 1 - w 1*v 0
  have hd : D ≠ 0 := area_ne hv hw he
  let M : Mat F 2 := Matrix.of fun i => if i = 0 then D⁻¹ • w else v
  have h0 : M 0 = D⁻¹ • w := rfl
  have h1 : M 1 = v := rfl
  have hm : M.det = 1 := by
    rw [Matrix.det_fin_two,h0,h1,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_assoc,mul_assoc,← mul_sub]
    exact inv_mul_cancel₀ hd
  refine ⟨fromDet M hm,?_,?_⟩
  · rw [turn_pole]; exact congrArg lineOf h1
  rw [turn_pole]
  exact (congrArg lineOf h0).trans (line_smul (inv_ne_zero hd) w)

theorem pole_pair (F : Type) [Field F] : Base (plane F) 2 [pole F 1,pole F 0] := by
  constructor
  · refine ⟨⟨by simp [poles F],?_⟩,rfl⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> exact pole_point _ _
  intro L hL
  have hh := hL.2
  match L with
  | [] | [_] | _::_::_::_ => simp at hh
  | [A,C] =>
    have h : Admissible [A,C] := hL.1
    have he : A ≠ C := by simpa using h.1
    obtain ⟨g,ha,hc⟩ := sl_pair (h.2 A (by simp)) (h.2 C (by simp)) he
    exact ⟨g,show [turn g.val (pole F 1),turn g.val (pole F 0)] = [A,C] by rw [ha,hc]⟩

theorem pole_first (F : Type) [Field F] : Base (plane F) 1 [pole F 1] := by
  constructor
  · refine ⟨⟨by simp,fun x hx => ?_⟩,rfl⟩
    rw [List.mem_singleton] at hx
    rw [hx];exact pole_point _ _
  intro L hL
  have hh := hL.2
  match L with
  | [] | _::_::_ => simp at hh
  | [A] =>
    by_cases he : A = pole F 1
    · exact ⟨1,by rw [move_one,he]⟩
    have h : Admissible [A] := hL.1
    obtain ⟨g,ha,_⟩ := sl_pair (h.2 A (by simp)) (pole_point _ _) he
    exact ⟨g,show [turn g.val (pole F 1)] = [A] by rw [ha]⟩

#print axioms area_ne
#print axioms sl_pair
#print axioms pole_pair
#print axioms pole_first

end WeightProof.Rays
