module

public import Research.CubicBound

/-! Only the two values on s and t are required for each of the six orders. -/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.CoverOrders

open BeilinsonSoule.FrameRoute BeilinsonSoule.OrderWitness BeilinsonSoule.CubicBound
open BeilinsonSoule.PoleUnits

variable {k V : Type} [Field k] [AddCommGroup V]

theorem sum_min (v : Order k) (x y z : kˣ) (e : (x:k)+y=z)
    (lt : v.v x < v.v y) : v.v z = v.v x := by
  rcases lt_trichotomy (v.v z) (v.v x) with h|h|h
  · have a := v.triangle z x y (above_unit v z x h) (above_unit v z y (lt_trans h lt))
    rw [e] at a
    exact (obstruction v z a).elim
  · exact h
  · have a := v.triangle x z (-y) (above_unit v x z h)
      (above_unit v x (-y) (by rwa [OrderWitness.neg]))
    rw [← e,add_neg_cancel_right] at a
    exact (obstruction v x a).elim

theorem sub_min (v : Order k) (x y z : kˣ) (e : (x:k)-y=z)
    (ne : v.v x ≠ v.v y) : v.v z = min (v.v x) (v.v y) := by
  have u : (x:k)+((-y : kˣ):k)=z := by simpa only [Units.val_neg,sub_eq_add_neg] using e
  rcases lt_or_gt_of_ne ne with h|h
  · rw [min_eq_left h.le]
    exact sum_min v x (-y) z u (by rwa [OrderWitness.neg])
  · rw [min_eq_right h.le,← OrderWitness.neg v y]
    exact sum_min v (-y) x z ((add_comm _ _).trans u) (by rwa [OrderWitness.neg])

theorem order4 (v : Order k) (s t l z w : kˣ)
    (hl : (l:k) = (s:k)-1) (hz : (z:k) = (s:k)*(1-(t:k)^3)) (hw : (w:k) = (z:k)-1)
    (a b : ℤ) (hs : v.v s = a) (ht : v.v t = b)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + min 0 (3*b) ≠ 0) :
    witness4 v s t l z w a b (min a 0) (a + min 0 (3*b)) (min (a + min 0 (3*b)) 0) := by
  have el : v.v l = min a 0 := by
    have e := sub_min v s 1 l (by simpa only [Units.val_one] using hl.symm)
      (by rw [hs,OrderWitness.one];exact ha)
    rwa [hs,OrderWitness.one] at e
  have ez : v.v z = a + min 0 (3*b) := by
    have e := sub_min v 1 (t^3) (z/s) (by
      simp only [Units.val_one,Units.val_pow_eq_pow_val,Units.val_div_eq_div_val]
      rw [hz]; field_simp) (by
        rw [OrderWitness.one,vpow,ht]
        norm_num
        omega)
    rw [vdiv,hs,OrderWitness.one,vpow,ht] at e
    norm_num at e
    omega
  have ew := sub_min v z 1 w (by simpa only [Units.val_one] using hw.symm)
    (by rw [ez,OrderWitness.one];exact hc)
  rw [ez,OrderWitness.one] at ew
  exact ⟨hs,ht,el,ez,ew⟩

theorem order23 (v : Order k) (s t l w : kˣ)
    (hl : (l:k) = (s:k)^2-1) (hw : (w:k) = (s:k)^2-(t:k)^6)
    (a b : ℤ) (hs : v.v s = a) (ht : v.v t = b)
    (ha : a ≠ 0) (hb : 2*a ≠ 6*b) :
    witness23 v s t l w a b (min (2*a) 0) (min (2*a) (6*b)) := by
  have e := sub_min v (s^2) 1 l (by simpa using hl.symm)
    (by rw [vpow,hs,OrderWitness.one];norm_num;omega)
  have f := sub_min v (s^2) (t^6) w (by simpa using hw.symm)
    (by rw [vpow,vpow,hs,ht];norm_num;omega)
  rw [vpow,hs,OrderWitness.one] at e
  rw [vpow,vpow,hs,ht] at f
  norm_num at e f
  exact ⟨hs,ht,e,f⟩

theorem four (F : Q kˣ → V) (laws : Law F)
    (s t l z w : kˣ) (v₁ v₂ v₃ : Order k)
    (hl : (l:k) = (s:k)-1) (hz : (z:k) = (s:k)*(1-(t:k)^3)) (hw : (w:k) = (z:k)-1)
    (h₁ : v₁.v s = 1 ∧ v₁.v t = -2)
    (h₂ : v₂.v s = 1 ∧ v₂.v t = 1)
    (h₃ : v₃.v s = -1 ∧ v₃.v t = -1) :
    -F (ab4Q s t l z w) + F (ac4Q s t l z w) - F (bc4Q s t l z w) = 0 := by
  apply cancel4 F laws s t l z w v₁ v₂ v₃
  · exact order4 _ _ _ _ _ _ hl hz hw _ _ h₁.1 h₁.2 (by decide) (by decide) (by decide)
  · exact order4 _ _ _ _ _ _ hl hz hw _ _ h₂.1 h₂.2 (by decide) (by decide) (by decide)
  · exact order4 _ _ _ _ _ _ hl hz hw _ _ h₃.1 h₃.2 (by decide) (by decide) (by decide)

theorem mixed (F : Q kˣ → V) (laws : Law F)
    (s t l w : kˣ) (v₁ v₂ v₃ : Order k)
    (hl : (l:k) = (s:k)^2-1) (hw : (w:k) = (s:k)^2-(t:k)^6)
    (h₁ : v₁.v s = -1 ∧ v₁.v t = 1)
    (h₂ : v₂.v s = 1 ∧ v₂.v t = 2)
    (h₃ : v₃.v s = -2 ∧ v₃.v t = -1) :
    -F (ab23Q s t l w) + F (ac23Q s t l w) - F (bc23Q s t l w) = 0 := by
  apply cancel23 F laws s t l w v₁ v₂ v₃
  · exact order23 _ _ _ _ _ hl hw _ _ h₁.1 h₁.2 (by decide) (by decide)
  · exact order23 _ _ _ _ _ hl hw _ _ h₂.1 h₂.2 (by decide) (by decide)
  · exact order23 _ _ _ _ _ hl hw _ _ h₃.1 h₃.2 (by decide) (by decide)

end BeilinsonSoule.CoverOrders
