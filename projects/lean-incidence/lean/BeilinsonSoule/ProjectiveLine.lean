module

public import BeilinsonSoule.FareyFit

/-!
Projective coordinates on the line, with infinity represented by none.
No choice of an affine chart is needed in the transformation formula.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Farey

open scoped Classical

variable {F : Type*} [Field F]

def top : Option F → F
  | none => 1
  | some x => x

def bot : Option F → F
  | none => 0
  | some _ => 1

def det (x y : Option F) : F := top x * bot y - bot x * top y

theorem det_swap (x y : Option F) : det y x = -det x y := by unfold det; ring

def cr (a b c d : Option F) := det a c * det b d / (det a d * det b c)

theorem cr_swap12 (a b c d : Option F) : cr b a c d = (cr a b c d)⁻¹ := by
  unfold cr
  rw [inv_div,mul_comm (det b c),mul_comm (det b d)]

theorem cr_swap34 (a b c d : Option F) : cr a b d c = (cr a b c d)⁻¹ := by
  unfold cr
  rw [inv_div]

theorem cr_swap23 (a b c d : Option F) (e : det a d * det b c ≠ 0) :
    cr a c b d = 1 - cr a b c d := by
  unfold cr
  rw [det_swap b c,mul_neg,div_neg,← neg_div,← div_self e,← sub_div]
  congr 1
  unfold det
  ring

structure Mob (F : Type*) [Field F] where
  a : F
  b : F
  c : F
  d : F
  ok : a*d-b*c ≠ 0

namespace Mob

def num (m : Mob F) (x : Option F) := m.a*top x + m.b*bot x
def den (m : Mob F) (x : Option F) := m.c*top x + m.d*bot x

def act (m : Mob F) (x : Option F) : Option F :=
  if m.den x = 0 then none else some (m.num x / m.den x)

def factor (m : Mob F) (x : Option F) :=
  if m.den x = 0 then m.num x else m.den x

theorem factor_ne (m : Mob F) (x : Option F) : m.factor x ≠ 0 := by
  unfold factor
  split
  next e =>
    intro h
    apply m.ok
    cases x with
    | none =>
      simp [num,den,top,bot] at h e
      simp [e,h]
    | some x =>
      simp [num,den,top,bot] at h e
      linear_combination m.a * e - m.c * h
  next e => exact e

theorem lift (m : Mob F) (x : Option F) :
    m.factor x * top (m.act x) = m.num x ∧ m.factor x * bot (m.act x) = m.den x := by
  by_cases h : m.den x = 0
  · simp [act,factor,h,top,bot]
  · simp [act,factor,h,top,bot]
    field_simp

theorem det_act (m : Mob F) (x y : Option F) :
    m.factor x * m.factor y * det (m.act x) (m.act y) = (m.a*m.d-m.b*m.c) * det x y := by
  obtain ⟨p,q⟩ := m.lift x
  obtain ⟨r,s⟩ := m.lift y
  calc
    _ = m.factor x * top (m.act x) * (m.factor y * bot (m.act y)) -
        m.factor x * bot (m.act x) * (m.factor y * top (m.act y)) := by unfold det; ring
    _ = _ := by rw [p,s,q,r]; unfold num den det; ring

theorem cr_act (m : Mob F) (a b c d : Option F) :
    cr (m.act a) (m.act b) (m.act c) (m.act d) = cr a b c d := by
  have n := mul_ne_zero (mul_ne_zero (m.factor_ne a) (m.factor_ne c))
    (mul_ne_zero (m.factor_ne b) (m.factor_ne d))
  unfold cr
  rw [← mul_div_mul_left _ _ n]
  rw [mul_mul_mul_comm (m.factor a * m.factor c) (m.factor b * m.factor d),
    m.det_act,m.det_act]
  rw [show (m.factor a * m.factor c) * (m.factor b * m.factor d) =
      (m.factor a * m.factor d) * (m.factor b * m.factor c) by ring,
    mul_mul_mul_comm (m.factor a * m.factor d) (m.factor b * m.factor c),
    m.det_act,m.det_act]
  rw [mul_mul_mul_comm _ (det a c),mul_mul_mul_comm _ (det a d),
    mul_div_mul_left _ _ (mul_ne_zero m.ok m.ok)]

end Mob

end BeilinsonSoule.Farey
