module

public import Research.RawLabels
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.RawLift


variable {F V : Type*} [Field F] [AddCommGroup V]

def det (x y : F × F) := x.1*y.2 - x.2*y.1

def mix (t : F) (x y : F × F) : F × F :=
  ((1-t)*x.1 + t*y.1, (1-t)*x.2 + t*y.2)

theorem mix_left (x y : F × F) : mix 0 x y = x := by simp [mix]

theorem mix_right (x y : F × F) : mix 1 x y = y := by simp [mix]

theorem mix_reverse (t : F) (x y : F × F) :
    mix (1-t) x y = mix t y x := by
  ext <;> simp [mix,add_comm]

theorem det_swap (x y : F × F) : det y x = -det x y := by unfold det;ring

theorem pluecker (a b c d : F × F) :
    det a d * det b c - det a c * det b d = -(det a b * det c d) := by
  unfold det
  ring

def cross (a b c d : F × F) :=
  det a c * det b d / (det a d * det b c)

theorem cross_complement (a b c d : F × F)
    (h : det a d * det b c ≠ 0) :
    1 - cross a b c d = -(det a b*det c d)/(det a d*det b c) := by
  rw [cross,← pluecker,sub_div,div_self h]

theorem cross_swap (a b c d : F × F) : cross b a c d = (cross a b c d)⁻¹ := by
  unfold cross
  rw [inv_div, mul_comm (det b c),mul_comm (det b d)]

theorem cross_mid (a b c d : F × F)
    (h : det a d * det b c ≠ 0) :
    cross a c b d = 1 - cross a b c d := by
  rw [cross_complement a b c d h, cross, det_swap b c, mul_neg, div_neg,neg_div]

def hom (t : F) (a : (F × F) × (F × F)) := mix t a.1 a.2

def lineRatio (t : F) (a b : (F × F) × (F × F)) :=
  det (hom t a) (hom t b) / det (hom (1-t) a) (hom (1-t) b)

theorem lineRatio_sym (t : F) (a b : (F × F) × (F × F)) :
    lineRatio t b a = lineRatio t a b := by
  unfold lineRatio
  rw [det_swap (hom t a),det_swap (hom (1-t) a),neg_div_neg_eq]

theorem lineRatio_inv (t : F) (a b : (F × F) × (F × F)) :
    lineRatio (1-t) a b = (lineRatio t a b)⁻¹ := by
  unfold lineRatio
  rw [sub_sub_cancel,inv_div]

def lifted (t : F) (a b c d : (F × F) × (F × F)) :=
  cross (hom t a) (hom t b) (hom t c) (hom t d)

theorem lifted_zero (a b c d : (F × F) × (F × F)) :
    lifted 0 a b c d = cross a.1 b.1 c.1 d.1 := by simp [lifted,hom,mix_left]

theorem lifted_one (a b c d : (F × F) × (F × F)) :
    lifted 1 a b c d = cross a.2 b.2 c.2 d.2 := by simp [lifted,hom,mix_right]

theorem ratio_exchange (a b c d e g h i : F) :
    (a*b/(c*d))/(e*g/(h*i))=(a/e*(b/g))/(c/h*(d/i)) := by
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem lifted_ratio (t : F) (a b c d : (F × F) × (F × F)) :
    lifted t a b c d / lifted (1-t) a b c d =
      lineRatio t a c * lineRatio t b d / (lineRatio t a d * lineRatio t b c) :=
  ratio_exchange _ _ _ _ _ _ _ _

theorem lifted_complement (t : F) (a b c d : (F × F) × (F × F))
    (h : det (hom t a) (hom t d) * det (hom t b) (hom t c) ≠ 0)
    (g : det (hom (1-t) a) (hom (1-t) d) * det (hom (1-t) b) (hom (1-t) c) ≠ 0) :
    (1-lifted t a b c d) / (1-lifted (1-t) a b c d) =
      lineRatio t a b * lineRatio t c d / (lineRatio t a d * lineRatio t b c) := by
  unfold lifted
  rw [cross_complement _ _ _ _ h,cross_complement _ _ _ _ g]
  simp only [neg_div, div_neg, neg_neg]
  exact ratio_exchange _ _ _ _ _ _ _ _

end BeilinsonSoule.RawLift
