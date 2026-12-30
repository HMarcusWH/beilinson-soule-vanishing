module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
Relative rank two elimination on the four entries of a matrix. The
residue map may have several components. The choices of an initial
pivot, a diagonal unit and approximations are exposed separately.
-/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.LocalTwo

@[ext]
structure Mat (R : Type) where
  a : R
  b : R
  c : R
  d : R

variable {R S : Type} [CommRing R] [CommRing S]

instance : Mul (Mat R) where
  mul x y := ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩

theorem matmul (x y : Mat R) :
    x*y = ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩ := rfl

def U (x : R) : Mat R := ⟨1,x,0,1⟩
def L (x : R) : Mat R := ⟨1,0,x,1⟩
def V (x : R) : Mat R := ⟨1+x,x,-x,1-x⟩
def D (x y : R) : Mat R := ⟨x,0,0,y⟩
def W (x y : R) : Mat R := ⟨x,0,y-x,y⟩

variable (s : R →+* S)

def level (g : Mat R) : Prop :=
  g.a*g.d-g.b*g.c = 1 ∧ s g.a = 1 ∧ s g.b = 0 ∧ s g.c = 0 ∧ s g.d = 1

theorem product {x y : Mat R} (a : level s x) (b : level s y) : level s (x*y) := by
  obtain ⟨p,h1,h2,h3,h4⟩ := a
  obtain ⟨q,k1,k2,k3,k4⟩ := b
  simp only [level,matmul,map_mul,map_add,h1,h2,h3,h4,k1,k2,k3,k4]
  refine ⟨?_,by simp⟩
  linear_combination (y.a*y.d-y.b*y.c)*p + q

theorem up {x : R} (a : s x = 0) : level s (U x) := by simp [U,level,a]
theorem low {x : R} (a : s x = 0) : level s (L x) := by simp [L,level,a]
theorem third {x : R} (a : s x = 0) : level s (V x) := by
  exact ⟨by dsimp [V]; ring, by simp [V,a]⟩

theorem third_conj (x : R) : V x = L (-1) * U x * L 1 := by
  ext <;> dsimp [U,V,L,matmul] <;> ring

theorem diagonal (x y : R) (h : x*y = 1) :
    D x y = L (1-y) * V (x-1) * U (-(x-1)*y) := by
  ext <;> dsimp [D,L,U,V,matmul]
  · ring
  · linear_combination (x-1)*h
  · linear_combination h
  · linear_combination (1+y-x*y)*h

theorem fraction {x y : R} (a : x*y = 1) (g : Mat R) (d : g.a*g.d-g.b*g.c = 1)
    (e : g.a = x) : g = L (g.c*y) * D x y * U (g.b*y) := by
  subst x
  ext <;> dsimp [L,D,U,matmul]
  · ring
  · linear_combination -g.b*a
  · linear_combination -g.c*a
  · linear_combination y*d - (g.d+g.b*g.c*y)*a

theorem pivot (z : R) {g : Mat R} (h : level s g) (e : s z = 0) :
    level s (U z*g) ∧ (U z*g).a = g.a+z*g.c := by
  exact ⟨product s (up s e) h,by simp [U,matmul]⟩

structure Char (f : Mat R → ℚ) : Prop where
  add : ∀ {g h}, level s g → level s h → f (g*h) = f g + f h

variable (f : Mat R → ℚ) (a : Char s f)

include a in
theorem gaussian {g : Mat R} (h : level s g)
    (pivotable : ∃ z, s z = 0 ∧ IsUnit (g.a+z*g.c))
    (kill : ∀ z, s z = 0 → f (U z) = 0 ∧ f (L z) = 0 ∧ f (V z) = 0) :
    f g = 0 := by
  obtain ⟨z,hz,w,hw⟩ := pivotable
  obtain ⟨m,ma⟩ := pivot s z h hz
  let v : Mat R := U z*g
  have eq : v.a = (w : R) := ma.trans hw.symm
  have r : level s v := m
  have sx : s (w : R) = 1 := by rw [← eq,r.2.1]
  let y : R := ↑w⁻¹
  have xy : (w : R)*y = 1 := w.mul_inv
  have sy : s y = 1 := by
    have e := congrArg s xy
    rw [map_mul,sx,one_mul,map_one] at e
    exact e
  have k1 : s (v.c*y) = 0 := by rw [map_mul,r.2.2.2.1,zero_mul]
  have k2 : s (v.b*y) = 0 := by rw [map_mul,r.2.2.1,zero_mul]
  have k3 : s (1-y) = 0 := by simp [sy]
  have k4 : s ((w:R)-1) = 0 := by simp [sx]
  have k5 : s (-((w:R)-1)*y) = 0 := by rw [map_mul,map_neg,k4];simp
  have la := low s k3
  have lb := third s k4
  have lc := up s k5
  have md := product s (product s la lb) lc
  have le : level s (D (w:R) y) := (diagonal _ _ xy).symm ▸ md
  have de : f (D (w:R) y) = 0 := by
    rw [diagonal _ _ xy,a.add (product s la lb) lc,a.add la lb,
      (kill _ k3).2.1,(kill _ k4).2.2,(kill _ k5).1]
    simp
  have fv : f v = 0 := by
    rw [fraction xy v r.1 eq,a.add (product s (low s k1) le) (up s k2),
      a.add (low s k1) le,(kill _ k1).2.1,de,(kill _ k2).1]
    simp
  change f (U z*g) = 0 at fv
  rw [a.add (up s hz) h,(kill _ hz).1,zero_add] at fv
  exact fv

end BeilinsonSoule.LocalTwo
