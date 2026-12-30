module

public import BeilinsonSoule.PlaneProjection

/-!
The positions used in five successive quadratic changes of plane.
Each of the five conic points occurs twice. At each step the old pivot
and the two labels chosen for that step are distinct.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Plane

variable {T : Type*} [AddCommGroup T]

def move (p x a b : T) := x+p-a-b

def legal (x a b : T) := x ≠ a ∧ x ≠ b ∧ a ≠ b

theorem five_moves (p x a b c d e : T)
    (sum : a+b+c+d+e = x+p+p)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bd : b ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (xe : x ≠ e)
    (tan : x+p ≠ a+b+a) (line : x+p ≠ a+b+c)
    (diff1 : p ≠ a+b) (diff2 : p ≠ a+d) :
    let x₁ := move p x a b
    let x₂ := move p x₁ a c
    let x₃ := move p x₂ d e
    let x₄ := move p x₃ b d
    let x₅ := move p x₄ c e
    legal x a b ∧ legal x₁ a c ∧ legal x₂ d e ∧ legal x₃ b d ∧
      legal x₄ c e ∧ x₅ = p-x := by
  dsimp only [move]
  refine ⟨⟨xa,xb,ab⟩,⟨?_,?_,ac⟩,⟨?_,?_,de⟩,⟨?_,?_,bd⟩,⟨?_,?_,ce⟩,?_⟩
  · intro h
    apply tan
    rw [← sub_eq_zero]
    convert sub_eq_zero.mpr h using 1
    abel
  · intro h
    apply line
    rw [← sub_eq_zero]
    convert sub_eq_zero.mpr h using 1
    abel
  · intro h
    apply ae
    rw [← sub_eq_zero]
    have w := congrArg₂ (· + ·) (sub_eq_zero.mpr h) (sub_eq_zero.mpr sum)
    rw [add_zero] at w
    convert neg_eq_zero.mpr w using 1
    abel
  · intro h
    apply ad
    rw [← sub_eq_zero]
    have w := congrArg₂ (· + ·) (sub_eq_zero.mpr h) (sub_eq_zero.mpr sum)
    rw [add_zero] at w
    convert neg_eq_zero.mpr w using 1
    abel
  · intro h
    apply diff1
    rw [← sub_eq_zero]
    have w := congrArg₂ (· + ·) (sub_eq_zero.mpr h) (sub_eq_zero.mpr sum)
    rw [add_zero] at w
    convert w using 1
    abel
  · intro h
    apply diff2
    rw [← sub_eq_zero]
    have w := congrArg₂ (· + ·) (sub_eq_zero.mpr h) (sub_eq_zero.mpr sum)
    rw [add_zero] at w
    convert w using 1
    abel
  · intro h
    apply xe
    rw [← sub_eq_zero]
    have w := congrArg₂ (· + ·) (sub_eq_zero.mpr h)
      (congrArg (fun z => z+z) (sub_eq_zero.mpr sum))
    simp only [add_zero] at w
    convert neg_eq_zero.mpr w using 1
    abel
  · intro h
    apply xc
    rw [← sub_eq_zero]
    have w := congrArg₂ (· + ·) (sub_eq_zero.mpr h)
      (congrArg (fun z => z+z) (sub_eq_zero.mpr sum))
    simp only [add_zero] at w
    convert neg_eq_zero.mpr w using 1
    abel
  · rw [← sub_eq_zero]
    have w := congrArg (fun z => -(z+z)) (sub_eq_zero.mpr sum)
    simp only [add_zero,neg_zero] at w
    convert w using 1
    abel

variable {K : Type*} [Field K]

theorem local_change (s c w u : K) (cs : c ≠ 0) (us : u ≠ 0) (ss : s ≠ 0)
    (h : c*w-s = s^2*u) :
    s*w / (c*w-s) = (1+s*u)/(c*u) := by
  have n : c*w-s ≠ 0 := by
    rw [h]
    exact mul_ne_zero (pow_ne_zero 2 ss) us
  apply (div_eq_div_iff n (mul_ne_zero cs us)).mpr
  rw [← sub_eq_zero]
  convert neg_eq_zero.mpr (sub_eq_zero.mpr h) using 1
  ring

end BeilinsonSoule.Plane
