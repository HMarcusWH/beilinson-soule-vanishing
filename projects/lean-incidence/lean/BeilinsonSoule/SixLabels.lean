module

public import BeilinsonSoule.Trapezoid
public import Mathlib.Tactic.Abel

/-!
The fifteen terms of the signed five-point moment. Directions are
written additively. A lift to six labels of sum zero is unique up to a
common element of order dividing two. Every pairing of the six labels
occurs once in the formula.
-/

@[expose] public section

namespace BeilinsonSoule.Six

structure Labels (G : Type*) where
  a : G
  b : G
  c : G
  d : G
  e : G
  f : G

structure Chart (G : Type*) where
  A : G
  B : G
  C : G
  D : G
  E : G

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V]

def total (x : Labels G) := x.a+x.b+x.c+x.d+x.e+x.f

def chart (x : Labels G) : Chart G :=
  ⟨x.a+x.b, -(x.c+x.e), -(x.c+x.d), x.a+x.f, x.a-x.c⟩

def expand (t : Chart G) (a : G) : Labels G :=
  ⟨a, t.A-a, a-t.E, t.E-t.C-a, t.E-t.B-a, t.D-a⟩

def rad (t : Chart G) : G := t.A+t.D+t.E-t.B-t.C

theorem read (t : Chart G) (a : G) : chart (expand t a) = t := by
  obtain ⟨A,B,C,D,E⟩ := t
  simp only [chart, expand]
  congr 1 <;> abel

theorem balance (t : Chart G) (a : G) :
    total (expand t a) = rad t - (a+a) := by
  simp only [total, expand, rad]
  abel

theorem lift (twice : ∀ g : G, ∃ a : G, a+a = g) (t : Chart G) :
    ∃ x : Labels G, total x = 0 ∧ chart x = t := by
  obtain ⟨a,ha⟩ := twice (rad t)
  exact ⟨expand t a, by rw [balance,ha,sub_self],read ..⟩

theorem recover (x : Labels G) : expand (chart x) x.a = x := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  simp only [chart, expand]
  congr 1 <;> abel

def move (t : G) (x : Labels G) : Labels G :=
  ⟨x.a+t,x.b+t,x.c+t,x.d+t,x.e+t,x.f+t⟩

theorem ambiguity (x y : Labels G) (hx : total x = 0) (hy : total y = 0)
    (eq : chart x = chart y) : ∃ t : G, t+t = 0 ∧ y = move t x := by
  have two (z : Labels G) (h : total z = 0) : rad (chart z) = z.a+z.a := by
    apply sub_eq_zero.mp
    rw [← balance, recover, h]
  have e := (two x hx).symm.trans ((congrArg rad eq).trans (two y hy))
  let t := y.a-x.a
  have ht : t+t = 0 := by
    unfold t
    rw [sub_add_sub_comm, e, sub_self]
  have neg : -t = t := by
    calc
      -t = t - (t+t) := by abel
      _ = _ := by rw [ht, sub_zero]
  refine ⟨t,ht,?_⟩
  have a : y.a = x.a+t := by unfold t; abel
  calc
    y = expand (chart y) y.a := (recover y).symm
    _ = expand (chart x) (x.a+t) := by rw [eq,a]
    _ = move t (expand (chart x) x.a) := by
      simp only [expand, move, sub_eq_add_neg, neg_add, neg]
      congr 1 <;> abel
    _ = move t x := by rw [recover]

def triangle (h : G → V) (x y : G) := h x - h y + h (y-x)

def moment (h : G → V) (t : Chart G) :=
  triangle h t.A t.C - triangle h t.B t.D +
  triangle h (t.B-t.A) (t.E-t.A) -
  triangle h (t.B+t.C-t.A-t.D) (t.E-t.A-t.D) +
  triangle h (t.C-t.D) (t.E-t.D)

def pairs (h : G → V) (x : Labels G) :=
  h (x.a+x.b) + h (x.a+x.c) + h (x.a+x.d) + h (x.a+x.e) + h (x.a+x.f) +
  h (x.b+x.c) + h (x.b+x.d) + h (x.b+x.e) + h (x.b+x.f) +
  h (x.c+x.d) + h (x.c+x.e) + h (x.c+x.f) +
  h (x.d+x.e) + h (x.d+x.f) + h (x.e+x.f)

theorem pair_formula (h : G → V) (odd : ∀ x, h (-x) = -h x) (x : Labels G)
    (bal : total x = 0) : moment h (chart x) = pairs h x := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  simp only [total] at bal
  have ef : f = -(a+b+c+d+e) := by
    calc
      _ = a+b+c+d+e+f - (a+b+c+d+e) := by abel
      _ = _ := by rw [bal, zero_sub]
  simp only [moment, chart, triangle, pairs]
  have t2 : -(c+d)-(a+b) = e+f := by rw [ef]; abel
  have t5 : a+f- -(c+e) = -(b+d) := by rw [ef]; abel
  have t6 : -(c+e)-(a+b) = d+f := by rw [ef]; abel
  have t7 : a-c-(a+b) = -(b+c) := by abel
  have t8 : a-c-(a+b)- (-(c+e)-(a+b)) = a+e := by abel
  have t9 : -(c+e)+ -(c+d)-(a+b)-(a+f) = -(a+c) := by rw [ef]; abel
  have t10 : a-c-(a+b)-(a+f) = d+e := by rw [ef]; abel
  have t11 : a-c-(a+b)-(a+f)- (-(c+e)+ -(c+d)-(a+b)-(a+f)) = -(b+f) := by rw [ef]; abel
  have t12 : -(c+d)-(a+f) = b+e := by rw [ef]; abel
  have t13 : a-c-(a+f) = -(c+f) := by rw [ef]; abel
  have t14 : a-c-(a+f)- (-(c+d)-(a+f)) = a+d := by rw [ef]; abel
  rw [t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t2]
  simp only [odd]
  abel

end BeilinsonSoule.Six
