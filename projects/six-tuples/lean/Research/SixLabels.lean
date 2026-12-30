module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel

/-!
Projective coordinates on six entries. The scale is retained, so
no extraction of a square root and no restriction on characteristic
are needed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.SixLabels

variable {k V : Type} [Field k] [AddCommGroup V]

def col (a c b d f g : k) :=
  (f*g-b*d)*(a+c) + (a*c-f*g)*(b+d) + (b*d-a*c)*(f+g)

def residual (a c b d f g K : k) :=
  (a+c+b+d+f+g) - K*(1/a+1/c+1/b+1/d+1/f+1/g)

def labels (L : k → V) (a c b d f g K : k) :=
  L (a*c/K) +
  L (a*b/K) +
  L (a*d/K) +
  L (a*f/K) +
  L (a*g/K) +
  L (c*b/K) +
  L (c*d/K) +
  L (c*f/K) +
  L (c*g/K) +
  L (b*d/K) +
  L (b*f/K) +
  L (b*g/K) +
  L (d*f/K) +
  L (d*g/K) +
  L (f*g/K)

def edgeSum (L : k → V) (a c b d f g : k) :=
  L (f*g/(b*d)) +
  L (a/d) +
  L (a/b) +
  L (f/c) +
  L (g/c) +
  L (c/d) +
  L (c/b) +
  L (f/a) +
  L (g/a) +
  L (a*c/(f*g)) +
  L (b/g) +
  L (b/f) +
  L (d/g) +
  L (d/f) +
  L (b*d/(a*c))

def lamp (L : k → V) (x y : k) := L y - L x - L (y/x)

def five (L : k → V) (a c b d f g : k) :=
  lamp L (a/f) (b/f) - lamp L (d/f) (c/f) + lamp L (d/a) (g/a)
  - lamp L (b*d/(a*c)) (f*g/(a*c)) + lamp L (b/c) (g/c)

variable (a c b d f g : k) (ha : a ≠ 0) (hc : c ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
include ha hc hb hd hf hg

theorem product :
    a*c*(a*c*b/(f*g))*(a*c*d/(f*g))*(b*d*f/(f*g))*(b*d*g/(f*g)) =
    (a*c*b*d/(f*g))^3 := by
  field_simp

theorem forward_balance :
    residual a c (a*c*b/(f*g)) (a*c*d/(f*g)) (b*d*f/(f*g)) (b*d*g/(f*g))
      (a*c*b*d/(f*g)) = col a c b d f g / (f*g) := by
  unfold residual col
  field_simp
  ring

theorem edge_formula (L : k → V) :
    labels L a c (a*c*b/(f*g)) (a*c*d/(f*g)) (b*d*f/(f*g)) (b*d*g/(f*g))
      (a*c*b*d/(f*g)) = edgeSum L a c b d f g := by
  unfold labels edgeSum
  have e0 : (a)*(c)/(a*c*b*d/(f*g)) = f*g/(b*d) := by field_simp
  have e1 : (a)*(a*c*b/(f*g))/(a*c*b*d/(f*g)) = a/d := by field_simp
  have e2 : (a)*(a*c*d/(f*g))/(a*c*b*d/(f*g)) = a/b := by field_simp
  have e3 : (a)*(b*d*f/(f*g))/(a*c*b*d/(f*g)) = f/c := by field_simp
  have e4 : (a)*(b*d*g/(f*g))/(a*c*b*d/(f*g)) = g/c := by field_simp
  have e5 : (c)*(a*c*b/(f*g))/(a*c*b*d/(f*g)) = c/d := by field_simp
  have e6 : (c)*(a*c*d/(f*g))/(a*c*b*d/(f*g)) = c/b := by field_simp
  have e7 : (c)*(b*d*f/(f*g))/(a*c*b*d/(f*g)) = f/a := by field_simp
  have e8 : (c)*(b*d*g/(f*g))/(a*c*b*d/(f*g)) = g/a := by field_simp
  have e9 : (a*c*b/(f*g))*(a*c*d/(f*g))/(a*c*b*d/(f*g)) = a*c/(f*g) := by field_simp
  have e10 : (a*c*b/(f*g))*(b*d*f/(f*g))/(a*c*b*d/(f*g)) = b/g := by field_simp
  have e11 : (a*c*b/(f*g))*(b*d*g/(f*g))/(a*c*b*d/(f*g)) = b/f := by field_simp
  have e12 : (a*c*d/(f*g))*(b*d*f/(f*g))/(a*c*b*d/(f*g)) = d/g := by field_simp
  have e13 : (a*c*d/(f*g))*(b*d*g/(f*g))/(a*c*b*d/(f*g)) = d/f := by field_simp
  have e14 : (b*d*f/(f*g))*(b*d*g/(f*g))/(a*c*b*d/(f*g)) = b*d/(a*c) := by field_simp
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

theorem five_edges (L : k → V)
    (odd : ∀ x y : k, x ≠ 0 → y ≠ 0 → L (x/y) = -L (y/x)) :
    five L a c b d f g = edgeSum L a c b d f g := by
  unfold five lamp edgeSum
  rw [show (b/f)/(a/f) = b/a by field_simp,
      show (c/f)/(d/f) = c/d by field_simp,
      show (g/a)/(d/a) = g/d by field_simp,
      show (f*g/(a*c))/(b*d/(a*c)) = f*g/(b*d) by field_simp,
      show (g/c)/(b/c) = g/b by field_simp]
  rw [odd a f ha hf, odd b a hb ha, odd c f hc hf, odd d a hd ha,
      odd g d hg hd, odd (f*g) (a*c) (mul_ne_zero hf hg) (mul_ne_zero ha hc),
      odd b c hb hc, odd g b hg hb]
  abel

theorem fifteen (L : k → V)
    (odd : ∀ x y : k, x ≠ 0 → y ≠ 0 → L (x/y) = -L (y/x)) :
    five L a c b d f g =
    labels L a c (a*c*b/(f*g)) (a*c*d/(f*g)) (b*d*f/(f*g)) (b*d*g/(f*g))
      (a*c*b*d/(f*g)) := by
  rw [edge_formula a c b d f g ha hc hb hd hf hg, five_edges a c b d f g ha hc hb hd hf hg L odd]

omit ha hc hb hd hf hg in
theorem switch (L : k → V) :
    edgeSum L c a b d f g = edgeSum L a c b d f g := by
  unfold edgeSum
  rw [mul_comm c a]
  abel

omit ha hc hb hd hf hg in
theorem switch_col : col c a b d f g = col a c b d f g := by
  unfold col
  ring

end BeilinsonSoule.SixLabels
