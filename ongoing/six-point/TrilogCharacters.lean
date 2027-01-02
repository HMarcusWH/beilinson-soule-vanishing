import TrilogLogarithms
import Mathlib.Algebra.Category.Grp.Injective

/-!
Divisibility and specialization of the two arguments of a symbol pair.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace WeightProof.Trilog

/- Dilogarithmic functions with values in a rational vector space form a divisible group. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {a b c d e x y z u v w : F} {B : k → V} {C : F → V}

variable {P : F → F → V}

variable [Module ℚ V] {T : k → k → V}

def dilSpace (F V : Type) [Field F] [AddCommGroup V] [Module ℚ V] : Submodule ℚ (F → V) where
  carrier := {C | Dilog C}
  zero_mem' := by
    refine ⟨rfl,?_,?_,?_⟩
    · intro x _
      simp only [Pi.zero_apply,neg_zero]
    · intro x
      simp only [Pi.zero_apply,neg_zero]
    · intro a b c d e _
      simp only [PentSum,Pi.zero_apply,add_zero]
  add_mem' {C D} h g := by
    change Dilog C at h
    change Dilog D at g
    refine ⟨?_,?_,?_,?_⟩
    · rw [Pi.add_apply,h.zero,g.zero,add_zero]
    · intro x hx
      rw [Pi.add_apply,Pi.add_apply,h.inv x hx,g.inv x hx,neg_add]
    · intro x
      rw [Pi.add_apply,Pi.add_apply,h.sub,g.sub,neg_add]
    · intro a b c d e p
      have hh := h.pent a b c d e p
      have hg := g.pent a b c d e p
      unfold PentSum at hh hg
      simp only [PentSum,Pi.add_apply]
      exact (show _ = _ from by abel).trans ((congrArg₂ (· + ·) hh hg).trans (zero_add _))
  smul_mem' r C h := by
    change Dilog C at h
    refine ⟨?_,?_,?_,?_⟩
    · rw [Pi.smul_apply,h.zero,smul_zero]
    · intro x hx
      rw [Pi.smul_apply,Pi.smul_apply,h.inv x hx,smul_neg]
    · intro x
      rw [Pi.smul_apply,Pi.smul_apply,h.sub,smul_neg]
    · intro a b c d e p
      have hh := h.pent a b c d e p
      unfold PentSum at hh
      simp only [PentSum,Pi.smul_apply,← smul_add,hh,smul_zero]

abbrev divisibleSpace (V : Type) [AddCommGroup V] [Module ℚ V] : DivisibleBy V ℤ where
  div x n := (n : ℚ)⁻¹ • x
  div_zero x := by rw [Int.cast_zero,inv_zero,zero_smul]
  div_cancel {n} x hn := by
    rw [← Int.cast_smul_eq_zsmul ℚ,smul_inv_smul₀ (Int.cast_ne_zero.mpr hn)]

omit [Module ℚ V] in
theorem second_at (h : SymbolPair T) (t : k) : Dilog (fun x => T x t) := by
  refine ⟨congrFun h.first.zero t,fun x hx => congrFun (h.first.inv x hx) t,
    fun x => congrFun (h.first.sub x) t,?_⟩
  intro a b c d e p
  exact congrFun (h.first.pent a b c d e p) t

end

/- Extend the character on valuation units by divisibility. This needs no uniformizer and no choice of angular component. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {a b c d e x y z u v w : F} {B : k → V} {C : F → V}

variable {P : F → F → V}

variable [Module ℚ V] {T : k → k → V}

def valUnits (R : Place F k) : AddSubgroup (Additive Fˣ) where
  carrier := {x | Live R x.toMul.val}
  zero_mem' := live_at (at_one R) one_ne_zero
  add_mem' {x y} hx hy := live_mul (x := x.toMul.val) (y := y.toMul.val) hx hy
  neg_mem' {x} hx := by
    change Live R (x.toMul⁻¹).val
    rw [Units.val_inv_eq_inv_val]
    exact live_inv hx

def residueLog (R : Place F k) (h : SymbolPair T) : valUnits R →+ dilSpace k V where
  toFun x := ⟨_,second_at h (R.r x.val.toMul.val)⟩
  map_zero' := by
    apply Subtype.ext
    funext y
    change T y (R.r 1) = 0
    rw [R.one.2,log_one h]
  map_add' x y := by
    apply Subtype.ext
    funext t
    let a : F := x.val.toMul.val
    let b : F := y.val.toMul.val
    have ha : Live R a := x.property
    have hb : Live R b := y.property
    change T t (R.r (a*b)) = T t (R.r a) + T t (R.r b)
    rw [(R.mul ha.1 hb.1).2,h.mul _ _ _ ha.2 hb.2]

def unitAt (x : F) (hx : x ≠ 0) : Additive Fˣ := Additive.ofMul (Units.mk0 x hx)

theorem extended_log (R : Place F k) (h : SymbolPair T) :
    ∃ L : Additive Fˣ →+ dilSpace k V, ∀ (x : F) (hx : x ≠ 0), Live R x →
      ∀ a, (L (unitAt x hx)).val a = T a (R.r x) := by
  let _ : DivisibleBy (dilSpace k V) ℤ := divisibleSpace _
  obtain ⟨L,hL⟩ := (Module.Baer.of_divisible (dilSpace k V)).extension_property_addMonoidHom
    (valUnits R).subtype (valUnits R).subtype_injective (residueLog R h)
  refine ⟨L,?_⟩
  intro x hx hu a
  let m : valUnits R := ⟨unitAt x hx,hu⟩
  exact congrArg (fun y : dilSpace k V => y.val a) (DFunLike.congr_fun hL m)

end

/- A pairing on the residue field pulls back to a pairing upstairs, canonically on the diagonal. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {a b c d e x y z u v w : F} {B : k → V} {C : F → V}

variable {P : F → F → V}

variable [Module ℚ V] {T : k → k → V}

variable {L : Additive Fˣ →+ dilSpace k V}

def withZero (L : Additive Fˣ →+ dilSpace k V) (x : F) : dilSpace k V :=
  if h : x ≠ 0 then L (unitAt x h) else 0

theorem wz_zero (L : Additive Fˣ →+ dilSpace k V) : withZero L 0 = 0 := by
  simp only [withZero,ne_eq,not_true_eq_false,dite_false]

theorem wz_mul (L : Additive Fˣ →+ dilSpace k V) (hx : x ≠ 0) (hy : y ≠ 0) :
    withZero L (x*y) = withZero L x + withZero L y := by
  have he : unitAt (x*y) (mul_ne_zero hx hy) = unitAt x hx + unitAt y hy :=
    Additive.toMul.injective (Units.ext rfl)
  simp only [withZero,dite_eq_left hx,dite_eq_left hy,dite_eq_left (mul_ne_zero hx hy),
    he,map_add]

theorem wz_neg (L : Additive Fˣ →+ dilSpace k V) (x : F) : withZero L (-x) = withZero L x := by
  by_cases hx : x = 0
  · rw [hx,neg_zero]
  have hn := neg_ne_zero.mpr hx
  have he := wz_mul L hn hn
  rw [neg_mul_neg,wz_mul L hx hx,← two_smul ℚ,← two_smul ℚ] at he
  exact smul_right_injective _ (two_ne_zero : (2 : ℚ) ≠ 0) he.symm

def pull (R : Place F k) (L : Additive Fˣ →+ dilSpace k V) (x y : F) : V :=
  sp R (withZero L y).val x

theorem pull_valid (R : Place F k) (L : Additive Fˣ →+ dilSpace k V) :
    SymbolPair (pull R L) := by
  have hd (t : F) : Dilog (fun x => pull R L x t) :=
    dilog_specializes (show Dilog (withZero L t).val from (withZero L t).property) R
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact funext fun t => (hd t).zero
  · intro x hx
    exact funext fun t => (hd t).inv x hx
  · intro x
    exact funext fun t => (hd t).sub x
  · intro a b c d e p
    exact funext fun t => (hd t).pent _ _ _ _ _ p
  · intro s
    simp only [pull,wz_zero,sp,Submodule.coe_zero,Pi.zero_apply,ite_self]
  · intro s x y hx hy
    rw [pull,pull,pull,wz_mul L hx hy]
    by_cases hs : R.ok s
    · simp only [sp,ite_eq_left hs,Submodule.coe_add,Pi.add_apply]
    · simp only [sp,ite_eq_right hs,add_zero]
  · intro s x
    rw [pull,pull,wz_neg]

end

/- Diagonal evaluation is independent of every auxiliary extension. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {a b c d e x y z u v w : F} {B : k → V} {C : F → V}

variable {P : F → F → V}

variable [Module ℚ V] {T : k → k → V}

variable {L : Additive Fˣ →+ dilSpace k V}

theorem paired_pullback (R : Place F k) (h : SymbolPair T) :
    ∃ P : F → F → V, SymbolPair P ∧ onDiag P = sp R (onDiag T) := by
  obtain ⟨L,hL⟩ := extended_log R h
  refine ⟨pull R L,pull_valid R L,?_⟩
  funext x
  simp only [onDiag,pull,sp]
  by_cases hx : R.ok x
  · rw [ite_eq_left hx,ite_eq_left hx]
    by_cases hu : R.r x = 0
    · have hd : Dilog (withZero L x).val := (withZero L x).property
      rw [hu,hd.zero,h.zero]
    have hn : x ≠ 0 := fun he => hu (he.symm ▸ R.zero.2)
    rw [withZero,dite_eq_left hn]
    exact hL x hn ⟨hx,hu⟩ (R.r x)
  · rw [ite_eq_right hx,ite_eq_right hx]

end

#print axioms second_at
#print axioms extended_log
#print axioms wz_zero
#print axioms wz_mul
#print axioms wz_neg
#print axioms pull_valid
#print axioms paired_pullback

end WeightProof.Trilog
