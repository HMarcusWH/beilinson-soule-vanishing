module

public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! Quadratic descent, including characteristic two.
The input pair x,y is u and its conjugate, with both entries in the same field.
All identities can therefore be read in the fraction field of the two-point ring. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.NormOne

variable {k : Type} [Field k]

def eps (x y : k) := x/y

def nrm (x y : k) := x*y

def front (x y : k) := nrm (1 - eps x y) (1 - eps y x)

theorem one (x y : k) (hx : x ≠ 0) (hy : y ≠ 0) :
    nrm (eps x y) (eps y x) = 1 := by
  dsimp [nrm,eps]
  field_simp

theorem inverse (x y : k) : eps y x = (eps x y)⁻¹ := by
  simp [eps]

theorem descend (x y : k) (hy : y ≠ 0) :
    eps x y = 1 ↔ x = y := div_eq_one_iff_eq hy

theorem solve (a b : k) (hab : a ≠ b) :
    ∃ x y : k, x = a*y ∧ 1-x = b*(1-y) := by
  refine ⟨a*((1-b)/(a-b)), (1-b)/(a-b), rfl, ?_⟩
  have hn := sub_ne_zero.mpr hab
  field_simp
  ring

theorem trace_unit (w t u : k) (hw : w ≠ 0) (h : t+w*u ≠ 0) :
    u + w⁻¹*t ≠ 0 ∧ eps (t+w*u) (u+w⁻¹*t) = w := by
  have e : t+w*u = w*(u+w⁻¹*t) := by field_simp; ring
  have h' : u+w⁻¹*t ≠ 0 := by
    intro hr
    rw [hr,mul_zero] at e
    exact h e
  exact ⟨h', (div_eq_iff h').mpr e⟩

theorem nsub (x y : k) (hx : x ≠ 0) (hy : y ≠ 0) :
    front x y = nrm (x-y) (y-x) / nrm x y := by
  dsimp [front,eps,nrm]
  field_simp

theorem nsub_complement (x y : k) (hx : 1-x ≠ 0) (hy : 1-y ≠ 0) :
    front (1-x) (1-y) = nrm (x-y) (y-x) / nrm (1-x) (1-y) := by
  rw [nsub _ _ hx hy]
  dsimp [nrm]
  ring

theorem divided (x y : k) :
    eps ((1-x)*y) ((1-y)*x) = eps (1-x) (1-y) / eps x y := by
  dsimp [eps]
  rw [div_div_div_comm]
  simp [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

theorem nsub_divided (x y : k) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx' : 1-x ≠ 0) (hy' : 1-y ≠ 0) :
    front ((1-x)*y) ((1-y)*x) =
       nrm (x-y) (y-x) / (nrm x y * nrm (1-x) (1-y)) := by
  rw [nsub _ _ (mul_ne_zero hx' hy) (mul_ne_zero hy' hx)]
  have he : (1-x)*y - (1-y)*x = y-x := by ring
  have hf : (1-y)*x - (1-x)*y = x-y := by ring
  rw [he,hf]
  dsimp [nrm]
  ring

theorem norm_one_sub (x : k) (hx : x ≠ 0) (hu : 1-x ≠ 0) :
    eps (1-x) (1-x⁻¹) = -x := by
  have h : 1-x⁻¹ ≠ 0 := by
    intro he
    apply hu
    field_simp at he
    linear_combination -he
  dsimp [eps]
  apply (div_eq_iff h).mpr
  field_simp
  ring

theorem norm_one_square (x : k) : eps x x⁻¹ = x^2 := by
  simp [eps,pow_two]

theorem good_third (x y : k) (h : x ≠ y) : (1-x)*y ≠ (1-y)*x := by
  intro he
  apply h
  linear_combination -he

theorem auxiliary (u p q : k) (h : p ≠ q) (hu : u ≠ 0)
    (hv : 1-u ≠ 0) (hp : 1-p ≠ 0) (hq : 1-q ≠ 0) :
    p/u ≠ q/u ∧ p*(1-u)/(u*(1-p)) ≠ q*(1-u)/(u*(1-q)) ∧
    (1-u)/(1-p) ≠ (1-u)/(1-q) := by
  refine ⟨fun h' => h (by field_simp at h'; exact h'), ?_, ?_⟩
  · intro he
    apply h
    field_simp at he
    linear_combination he
  · intro he
    apply h
    field_simp at he
    linear_combination he

theorem divided_sub (u v : k) (hu : u ≠ 0) (hv : 1-v ≠ 0) :
    1 - v*(1-u)/(u*(1-v)) = (u-v)/(u*(1-v)) := by
  field_simp
  ring

theorem inverted_cross (u v : k) :
    u*(1-v)/(v*(1-u)) = (v*(1-u)/(u*(1-v)))⁻¹ := by
  simp

theorem interpolate (t u v q : k) (h : v-u = t*(t-1)*q) :
    u + (t*(t-1))*q = v := by
  rw [← h]
  abel

theorem same_residue (u x q : k) (hx : x = 0) : u+x*q = u := by simp [hx]

end BeilinsonSoule.NormOne
