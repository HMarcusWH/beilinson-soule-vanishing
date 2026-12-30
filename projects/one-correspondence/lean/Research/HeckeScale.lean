module

public import Research.HeckeLocal
public import Mathlib.Tactic.Linarith

/-!
The semilocal reduction. The denominator-clearing assumption is
congruence modulo (t^2 - 1) times the ideal, also in characteristic two.
-/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.LocalTwo

variable {R S : Type} [CommRing R] [CommRing S]

theorem sum_u (x y : R) : U (x+y) = U x * U y := by
  ext <;> simp [U,matmul,add_comm]
theorem sum_l (x y : R) : L (x+y) = L x * L y := by
  ext <;> simp [L,matmul,add_comm]
theorem sum_v (x y : R) : V (x+y) = V x * V y := by
  ext <;> dsimp [V,matmul] <;> ring

theorem scalar_u {t r : R} (e : t*r = 1) (z : R) :
    D t r * U z = U (t^2*z) * D t r := by
  ext <;> dsimp [D,U,matmul]
  · ring
  · linear_combination -(t*z)*e
  · ring
  · ring

theorem scalar_l {t r : R} (e : t*r = 1) (z : R) :
    D r t * L z = L (t^2*z) * D r t := by
  ext <;> dsimp [D,L,matmul]
  · ring
  · ring
  · linear_combination -(t*z)*e
  · ring

theorem scalar_v {t r : R} (e : t*r = 1) (z : R) :
    W t r * V z = V (t^2*z) * W t r := by
  ext <;> dsimp [W,V,matmul]
  · linear_combination -(t*z)*e
  · linear_combination -(t*z)*e
  · linear_combination (t*z)*e
  · linear_combination (t*z)*e

variable (s : R →+* S) (f : Mat R → ℚ) (a : Char s f)

include a in
theorem scaled {N : R → Mat R} (ok : ∀ {x}, s x = 0 → level s (N x))
    (plus : ∀ x y, N (x+y) = N x * N y) {d : Mat R} (hd : level s d)
    {t : R} (power : ∀ z, d * N z = N (t^2*z) * d)
    {x y z : R} (hy : s y = 0) (hz : s z = 0)
    (approx : x = y+(t^2-1)*z) (base : f (N y) = 0) : f (N x) = 0 := by
  have hx : s x = 0 := by simp [approx,hy,hz]
  have hw : s (t^2*z) = 0 := by simp [hz]
  have h := a.add hd (ok hz)
  rw [power,a.add (ok hw) hd] at h
  have eq : x+z = y+t^2*z := by rw [approx];ring
  have b : f (N (x+z)) = f (N (y+t^2*z)) := congrArg (fun u => f (N u)) eq
  rw [plus,plus,a.add (ok hx) (ok hz),a.add (ok hy) (ok hw)] at b
  linarith

include a in
theorem vanish (t r : R) (unit : t*r = 1) (one : s t = 1)
    (approx : ∀ x, s x = 0 → ∃ y z, s y = 0 ∧ s z = 0 ∧
        x = y+(t^2-1)*z ∧ f (U y) = 0 ∧ f (L y) = 0 ∧ f (V y) = 0)
    {g : Mat R} (h : level s g) (p : ∃ z, s z = 0 ∧ IsUnit (g.a+z*g.c)) :
    f g = 0 := by
  have inv : s r = 1 := by
    have e := congrArg s unit
    rw [map_mul,one,one_mul,map_one] at e
    exact e
  have m : level s (D t r) := by simp [level,D,one,inv,unit]
  have n : level s (D r t) := by simp [level,D,one,inv,show r*t=1 by rw [mul_comm,unit]]
  have l : level s (W t r) := by simp [level,W,one,inv,unit]
  apply gaussian s f a h p
  intro x hx
  obtain ⟨y,z,hy,hz,e,u,b,c⟩ := approx x hx
  exact ⟨scaled s f a (up s) sum_u m (scalar_u unit) hy hz e u,
    scaled s f a (low s) sum_l n (scalar_l unit) hy hz e b,
    scaled s f a (third s) sum_v l (scalar_v unit) hy hz e c⟩

end BeilinsonSoule.LocalTwo
