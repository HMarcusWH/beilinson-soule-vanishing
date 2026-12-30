module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! Numerator identities for the signed roots and the shift in characteristic two. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.SymbolAtoms

variable {k : Type} [Field k]

def p (z a : k) := z^2-a^2

def atom (z a : k) := (z-a)/(z+a)

theorem inv (z a : k) : atom z (-a) = (atom z a)⁻¹ := by
  simp [atom, sub_eq_add_neg]

theorem reflection (z a : k) : atom (-z) a = (atom z a)⁻¹ := by
  dsimp [atom]
  rw [inv_div,show -z-a = -(z+a) by ring, show -z+a = -(z-a) by ring,neg_div_neg_eq]

theorem at_one (x : k) (h : 1+x ≠ 0) (h2 : (2:k) ≠ 0) :
    atom 1 ((1-x)/(1+x)) = x := by
  unfold atom
  have eq : 1+(1-x)/(1+x) = 2/(1+x) := by field_simp; ring
  rw [eq]
  field_simp
  ring

theorem single (z a : k) (h : z+a ≠ 0) (g : z-a ≠ 0) :
    (1-atom z a)*(1-atom z (-a)) = -4*a^2/p z a := by
  dsimp [atom,p]
  rw [sub_neg_eq_add,← sub_eq_add_neg,show z^2-a^2 = (z+a)*(z-a) by ring]
  field_simp
  ring

theorem negative (z a : k) (h : z+a ≠ 0) (g : z-a ≠ 0) :
    (1+atom z a)*(1+atom z (-a)) = 4*z^2/p z a := by
  dsimp [atom,p]
  rw [sub_neg_eq_add,← sub_eq_add_neg,show z^2-a^2 = (z+a)*(z-a) by ring]
  field_simp
  ring

theorem pair_diff (z a b : k) :
    (z+a)*(z+b)-(z-a)*(z-b) = 2*z*(a+b) := by ring

theorem pair_sum (z a b : k) :
    (z+a)*(z+b)+(z-a)*(z-b) = 2*(z^2+a*b) := by ring

theorem triple_diff (z a b c : k) :
    (z+a)*(z+b)*(z+c)-(z-a)*(z-b)*(z-c) =
      2*((a+b+c)*z^2+a*b*c) := by ring

theorem triple_sum (z a b c : k) :
    (z+a)*(z+b)*(z+c)+(z-a)*(z-b)*(z-c) =
      2*z*(z^2+a*b+a*c+b*c) := by ring

theorem quartic_diff (z a b c d : k) :
    (z+a)*(z+b)*(z+c)*(z+d)-(z-a)*(z-b)*(z-c)*(z-d) =
      2*z*((a+b+c+d)*z^2+a*b*c+a*b*d+a*c*d+b*c*d) := by ring

theorem bridge (a b c d g : k) (h : (a+b+c+d)*g = a*c-b*d) :
    (a-g)*(c-g) = (b+g)*(d+g) := by
  linear_combination -h

theorem pole (a b c d g : k) (h : (a+b+c+d)*g = a*c-b*d) :
    (a-g)*(c+d) = (g+d)*(a+b) := by
  linear_combination -h

theorem shift (t a : k) : (t-a)*(t-a-1) = t*(t-1) + a*(a+1) - 2*a*t := by ring

theorem shifted_pair (t a b : k) (h : (2:k) = 0) :
    (t-a-1)*(t-b-1)-(t-a)*(t-b) = 1+a+b := by
  linear_combination -t*h

theorem shifted_orbit (t a : k) (h : (2:k) = 0) :
    (t-a-1)*(t-a-1-1) = (t-a)*(t-a-1) := by
  linear_combination -(t-a-1)*h

end BeilinsonSoule.SymbolAtoms
