module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Grids

variable {F : Type*} [Field F] {t c d a b u v : F}

theorem changed_D (t r x r₂ r₃ x₂ x₃ : F) :
    t*r+r₂+r₃-(t*x+x₂+x₃)=(r+r₂+r₃-(x+x₂+x₃))+(r-x)*(t-1) := by
  ring

theorem change_ratio (hd : d ≠ 0) (hc : c = a/d) (t : F) :
    (d+a*(t-1))/d=1+c*(t-1) := by
  rw [hc]
  field_simp

theorem change_product (a b d x y z t : F) (hp : a*b*d=x*y*z) :
    (t*a)*b*d=(t*x)*y*z := by
  linear_combination t*hp

theorem choose_change (hc : 1+c*(t-1) ≠ 0) (b : F) :
    let c' := c+b*(1+c*(t-1))
    (1+c'*(t-1))/(1+c*(t-1))=1+b*(t-1) := by
  dsimp
  rw [div_eq_iff hc]
  ring

theorem eps_ratio (a b x y : F) :
    (a/x)/(b/y)=(a/b)/(x/y) := by
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem common_product (a b t : F) (ht : t ≠ 0) :
    (a/t)/(b/t)=a/b := div_div_div_cancel_right₀ ht _ _

theorem scale_ratio (p d dn r rn : F) (hp : p ≠ 0) :
    (d/(p*dn))/(r/(p*rn))= (d/r)/(dn/rn) := by
  rw [eps_ratio,mul_div_mul_left _ _ hp]

theorem relative_epsilon (g z : F) (h : g ≠ 0) :
    g*(1-z+g⁻¹*z)=z+g*(1-z) := by
  field_simp
  ring

theorem relative_depth (z g : F) : z+g*(1-z)=1+(g-1)*(1-z) := by ring

theorem parameter_step (h : 1+u*v ≠ 0) :
    (1+u*a)/(1+u*v)-1=u*((a-v)/(1+u*v)) := by
  field_simp
  ring

theorem common_mixed_change (p t x y b : F) (ht : t ≠ 0)
    (hp : p ≠ 0) (hb : b ≠ 0) :
    t*x/(t*p)=x/p ∧ y/(t*p)=(y/p)/t ∧ t*x/b=t*(x/b) := by
  refine ⟨?_,?_,?_⟩ <;> field_simp

end BeilinsonSoule.Grids
