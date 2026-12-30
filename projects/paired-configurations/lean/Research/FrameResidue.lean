module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! A residue obstruction for the signed two-term moves, before the
three-term and square relations are imposed. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.FrameResidue

variable {k : Type} [Field k]

def diag (z : k) := (z,z,z,z)

def stepT (x y c d : k) := (x⁻¹,x*y,c*d,d⁻¹)

def den (x y c d : k) := (y-1)*(c*d-1)-d*((c-1)*(x*y-1))

def ratio (x y c d : k) :=
  (x*((y-1)*(c*d-1))-(c-1)*(x*y-1))/den x y c d

def stepS (x y c d : k) := (x⁻¹,x*y,ratio x y c d/x,x*d)

def prim (z : k) := z^3=1 ∧ z≠1

theorem unit (z : k) (p : prim z) : z ≠ 0 := by
  intro h
  have e := p.1
  simp [h] at e

theorem inverse (z : k) (p : prim z) : z⁻¹=z^2 := by
  apply mul_left_cancel₀ (unit _ p)
  rw [mul_inv_cancel₀ (unit _ p)]
  calc
    (1:k) = z^3 := p.1.symm
    _ = _ := by ring

theorem distinct (z : k) (p : prim z) : z⁻¹ ≠ z := by
  rw [inverse _ p]
  intro e
  apply p.2
  exact mul_left_cancel₀ (unit _ p) (by rw [mul_one,← pow_two,e])

theorem dual (z : k) (p : prim z) : prim z⁻¹ := by
  exact ⟨by rw [inv_pow,p.1,inv_one],fun h => p.2 (inv_eq_one.mp h)⟩

theorem good (z : k) (p : prim z) : z*z ≠ 1 ∧ z*z*z*z ≠ 1 := by
  constructor
  · rw [← pow_two,← inverse _ p]
    exact (dual _ p).2
  · rw [show z*z*z = z^3 by ring,p.1,one_mul]
    exact p.2

theorem denominator (z : k) (p : prim z) : den z z z z ≠ 0 := by
  have a : (1:k)-z ≠ 0 := sub_ne_zero.mpr p.2.symm
  have b : z-1 ≠ 0 := sub_ne_zero.mpr p.2
  have c := sub_ne_zero.mpr (good _ p).1
  rw [show den z z z z = (1-z)*((z-1)*(z*z-1)) by unfold den; ring]
  exact mul_ne_zero a (mul_ne_zero b c)

theorem one (z : k) (p : prim z) (hc : -(1:k) = 1) : ratio z z z z = 1 := by
  unfold ratio
  rw [show z*((z-1)*(z*z-1))-(z-1)*(z*z-1) = (-1)*den z z z z by unfold den; ring,
    hc,one_mul,div_self (denominator _ p)]

theorem moveT (z : k) (p : prim z) : stepT z z z z = diag z⁻¹ := by
  simp only [stepT,diag,← pow_two,inverse _ p]

theorem moveS (z : k) (p : prim z) (hc : -(1:k) = 1) :
    stepS z z z z = diag z⁻¹ := by
  simp only [stepS,diag,one _ p hc,one_div,← pow_two,inverse _ p]

def act (a : Bool) (x : k) := if a then x⁻¹ else x

theorem mul (a b : Bool) (z : k) :
    act (a ^^ b) z = act a (act b z) := by cases a <;> cases b <;> simp [act]

def path : List Bool → k → k
  | [],z => z
  | b::w,z => act b (path w z)

def parity : List Bool → Bool
  | [] => false
  | b::w => b ^^ parity w

theorem path_sign (w : List Bool) (z : k) : path w z = act (parity w) z := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [path,parity,mul,ih]

theorem no_loop (w : List Bool) (z : k) (p : prim z) (h : path w z = z) :
    parity w = false := by
  rw [path_sign] at h
  cases e : parity w
  · rfl
  · rw [e] at h
    exact (distinct _ p h).elim

end BeilinsonSoule.FrameResidue
