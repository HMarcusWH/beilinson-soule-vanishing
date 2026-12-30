module

public import BeilinsonSoule.CoordinatePowers
public import Mathlib.Algebra.Polynomial.Derivative

/-!
One simultaneous change of all parameters to arbitrary depth.
The coefficient ring may have positive characteristic. Only a
simple root modulo the value ideal is needed.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Coordinate

open Polynomial Finset

variable {R : Type*} [CommRing R]

theorem expansion (p : R[X]) (a y : R) :
    ∃ c : R, p.eval (a+y) = p.eval a + y * (derivative p).eval a + y^2 * c := by
  induction p using Polynomial.induction_on with
  | C u =>
    exact ⟨0,by simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u+v,?_⟩
    rw [eval_add,hu,hv,map_add,eval_add,eval_add]
    ring
  | monomial n u h =>
    obtain ⟨c,hc⟩ := h
    let p : R[X] := C u * X^n
    refine ⟨(derivative p).eval a + (a+y)*c,?_⟩
    have hx : derivative (p * X) = derivative p * X + p := by
      rw [derivative_mul,derivative_X,mul_one]
    rw [pow_succ,← mul_assoc,hx,eval_mul,eval_X,hc,eval_add]
    simp only [p,eval_mul,eval_X]
    ring

theorem adjust (p : R[X]) (a d e : R)
    (inv : d * (derivative p).eval a = 1 + p.eval a * e) (n : ℕ) :
    ∃ v c : R, p.eval (a + p.eval a * v) = p.eval a ^ (n+1) * c := by
  induction n with
  | zero => exact ⟨0,1,by simp⟩
  | succ n ih =>
    obtain ⟨v,c,hc⟩ := ih
    let r := p.eval a
    let t := a + r*v
    obtain ⟨b,hb⟩ := expansion (derivative p) a (r*v)
    let w := e + d * v * (derivative (derivative p)).eval a + d * r * v^2 * b
    have e1 : d * (derivative p).eval t = 1 + r*w := by
      unfold t
      rw [hb]
      unfold w
      rw [mul_add,mul_add,inv]
      unfold r
      ring
    let y := -(r^(n+1) * c * d)
    obtain ⟨u,hu⟩ := expansion p t y
    refine ⟨v - r^n * c * d,-c*w + r^n*c^2*d^2*u,?_⟩
    change p.eval (a + r * (v - r^n * c * d)) = r ^ (n+1+1) * (-c*w + r^n*c^2*d^2*u)
    rw [show a + r * (v-r^n*c*d) = t + y by unfold t y; rw [pow_succ]; ring,hu]
    change p.eval t = r ^ (n+1) * c at hc
    rw [hc]
    unfold y
    rw [show -(r^(n+1) * c * d) * (derivative p).eval t =
      -(r^(n+1) * c) * (d * (derivative p).eval t) by ring,e1]
    simp only [pow_succ]
    ring

theorem power_change {ι : Type*} (p : R[X]) (a d e : R)
    (inv : d * (derivative p).eval a = 1 + p.eval a * e)
    (x : ι → R) (s : Finset ι) (h : ∑ i ∈ s, x i = p.eval a)
    (b : ℕ) (hb : 0 < b) :
    ∃ (v : R) (y : ι → R), p.eval (a + p.eval a * v) = ∑ i ∈ s, x i ^ b * y i := by
  obtain ⟨v,c,hc⟩ := adjust p a d e inv (s.card * (b-1))
  obtain ⟨u,hu⟩ := distribute x s b _ hb (Nat.lt_succ_self _)
  refine ⟨v,fun i => u i * c,?_⟩
  rw [hc,← h,hu,sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc ..

end BeilinsonSoule.Coordinate
