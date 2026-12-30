module

public import Research.OrderWitness
public import Mathlib.Tactic.Group

/-!
A finite calculation with integer weights certifies the two nonzero
denominators at every use of a change of frame. The signed frame relation
in the quotient of symbols is an explicit hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.FrameRoute

open BeilinsonSoule.OrderWitness

abbrev Q (A : Type) := A × A × A × A

inductive Op
  | s | t | u | f
  deriving DecidableEq, Repr

open Op

variable {k G V : Type} [Field k] [CommGroup G] [Zero V]

def run1 : Op → Q G → Q G
  | s, (a,b,c,d) => (b,a,c,d)
  | t, (a,b,c,d) => (a,c,b,d)
  | u, (a,b,c,d) => (a,b,d,c)
  | f, (a,b,c,d) => (a⁻¹,a*b,c*d,d⁻¹)

def push : Op → Q ℤ → Q ℤ
  | s, (a,b,c,d) => (b,a,c,d)
  | t, (a,b,c,d) => (a,c,b,d)
  | u, (a,b,c,d) => (a,b,d,c)
  | f, (a,b,c,d) => (-a,a+b,c+d,-d)

def pull : Op → Q ℤ → Q ℤ
  | s, (a,b,c,d) => (b,a,c,d)
  | t, (a,b,c,d) => (a,c,b,d)
  | u, (a,b,c,d) => (a,b,d,c)
  | f, (a,b,c,d) => (b-a,b,c,c-d)

def cost (v : Order k) : Q kˣ → Q ℤ
  | (a,b,c,d) => (v.v a,v.v b,v.v c,v.v d)

def mon : Q ℤ → Q G → G
  | (a,b,c,d),(x,y,z,w) => x^a*y^b*z^c*w^d

def test : Q ℤ → Bool
  | (x,y,c,d) =>
    OrderWitness.clear (y+c+d) y 0 (x+y+c+d) (x+y+d) d &&
    OrderWitness.clear (x+y+c+d) (x+c+d) (x+y+c) x c 0

def dn : Q kˣ → k
  | (x,y,c,d) => ((y:k)-1)*((c:k)*d-1)-(d:k)*(((c:k)-1)*((x:k)*y-1))

def nm : Q kˣ → k
  | (x,y,c,d) => (x:k)*(((y:k)-1)*((c:k)*d-1))-((c:k)-1)*((x:k)*y-1)

theorem denominator (v : Order k) (p : Q kˣ) (h : test (cost v p) = true) :
    dn p ≠ 0 ∧ nm p ≠ 0 := by
  obtain ⟨x,y,c,d⟩ := p
  simp only [test,cost,Bool.and_eq_true] at h
  constructor
  · have u := OrderWitness.nonzero v (y*c*d) (-y) 1 (-(x*y*c*d)) (x*y*d) (-d)
      (by simpa only [OrderWitness.neg,v.mul,OrderWitness.one] using h.1)
    simp only [Units.val_mul,Units.val_neg,Units.val_one] at u
    intro g
    apply u
    unfold dn at g
    linear_combination g
  · have u := OrderWitness.nonzero v (x*y*c*d) (-(x*c*d)) (-(x*y*c)) x c (-1)
      (by simpa only [OrderWitness.neg,v.mul,OrderWitness.one] using h.2)
    simp only [Units.val_mul,Units.val_neg,Units.val_one] at u
    intro g
    apply u
    unfold nm at g
    linear_combination g

theorem cost_next (v : Order k) (p : Q kˣ) (i : Op) :
    cost v (run1 i p) = push i (cost v p) := by
  obtain ⟨x,y,c,d⟩ := p
  cases i <;> simp only [cost,run1,push,v.mul,OrderWitness.inv]

theorem mon_next (p : Q G) (m : Q ℤ) (i : Op) :
    mon (pull i m) (run1 i p) = mon m p := by
  obtain ⟨x,y,c,d⟩ := p
  obtain ⟨a,b,e,f'⟩ := m
  cases i <;> simp only [mon,run1,pull,mul_zpow,inv_zpow,zpow_sub]
  · ac_rfl
  · ac_rfl
  · ac_rfl
  · simp only [inv_inv]
    calc
      _ = x^a * (x^b*(x^b)⁻¹) * y^b * c^e * (d^e*(d^e)⁻¹) * d^f' := by ac_rfl
      _ = _ := by simp

structure Law (F : Q kˣ → V) : Prop where
  swap : ∀ i p, i ≠ Op.f → F (run1 i p) = 0 → F p = 0
  frame : ∀ p, dn p ≠ 0 → nm p ≠ 0 → F (run1 Op.f p) = 0 → F p = 0
  single : ∀ a b c d, a=1 ∨ a= -1 → F (a,b,c,d) = 0
  cancel : ∀ a b c d, a*b=1 → F (a,b,c,d) = 0

def valid : List Op → Q ℤ → Bool
  | [],_ => true
  | i::l,p => (if i=Op.f then test p else true) && valid l (push i p)

def last : List Op → Q G → Q G
  | [],p => p
  | i::l,p => last l (run1 i p)

def charge : List Op → Q ℤ → Q ℤ
  | [],p => p
  | i::l,p => charge l (pull i p)

theorem pairing (l : List Op) (m : Q ℤ) (p : Q G) :
    mon (charge l m) (last l p) = mon m p := by
  induction l generalizing m p with
  | nil => rfl
  | cons i l ih => rw [last,charge,ih,mon_next]

theorem transport (F : Q kˣ → V) (laws : Law F)
    (v : Order k) (l : List Op) (p : Q kˣ)
    (ok : valid l (cost v p) = true) (ending : F (last l p) = 0) : F p = 0 := by
  induction l generalizing p with
  | nil => exact ending
  | cons i l ih =>
    rw [valid,Bool.and_eq_true,← cost_next] at ok
    have e := ih _ ok.2 ending
    by_cases h : i = Op.f
    · subst i
      obtain ⟨a,b⟩ := denominator v p (by simpa only [ite_true] using ok.1)
      exact laws.frame _ a b e
    · exact laws.swap _ _ h e

theorem pair_end (F : Q kˣ → V) (laws : Law F)
    (v : Order k) (l : List Op) (p : Q kˣ) (m : Q ℤ)
    (ok : valid l (cost v p) = true) (w : mon m p = 1)
    (endrow : charge l m = (1,1,0,0)) : F p = 0 := by
  apply transport _ laws v l p ok
  rw [← pairing l m p, endrow] at w
  generalize last l p = q at *
  obtain ⟨a,b,c,d⟩ := q
  exact laws.cancel _ _ _ _ (by simpa only [mon,zpow_one,zpow_zero,mul_one] using w)

theorem one_end (F : Q kˣ → V) (laws : Law F)
    (v : Order k) (l : List Op) (p : Q kˣ) (m : Q ℤ)
    (ok : valid l (cost v p) = true) (w : mon m p = -1)
    (endrow : charge l m = (1,0,0,0)) : F p = 0 := by
  apply transport _ laws v l p ok
  rw [← pairing l m p, endrow] at w
  generalize last l p = q at *
  obtain ⟨a,b,c,d⟩ := q
  exact laws.single _ _ _ _ (Or.inr (by simpa only [mon,zpow_one,zpow_zero,mul_one] using w))

end BeilinsonSoule.FrameRoute
