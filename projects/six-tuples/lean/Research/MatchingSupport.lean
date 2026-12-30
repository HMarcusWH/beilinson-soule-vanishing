module

public import Research.MixedDefect

/-! A perfect matching and the obstruction for paths defined over
separate coefficient fields. The divisor interpretation of the
abstract order data is given in the paper. -/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.MatchingSupport

variable {k : Type} [Field k]

theorem matching (x y z a b c K : k) (hK : K ≠ 0)
    (h : x*y*z*a*b*c = K^3) :
    (x*y/K)*(z*a/K)*(b*c/K) = 1 := by
  field_simp
  linear_combination h

theorem internal (x y t z : k) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) (hz : z ≠ 0) :
    let a := -t
    let c := x
    let b := x/y
    let d := -y
    let f := x*z
    let g := -x*t/z
    f*g/(b*d) = x*t ∧ a*c/(f*g) = 1/x ∧ b*d/(a*c) = 1/t := by
  dsimp only
  constructor
  · field_simp
  constructor <;> field_simp

theorem opposite (x y t z : k) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) (hz : z ≠ 0) :
    let _a := -t
    let c := x
    let b := x/y
    let d := -y
    let f := x*z
    let g := -x*t/z
    f/c = z ∧ g/c = -t/z ∧ c/d = -x/y ∧ c/b = y ∧
    b/f = 1/(y*z) ∧ d/f = -y/(x*z) := by
  dsimp only
  repeat' first | constructor | field_simp

variable {I G : Type} [CommGroup G]

def Supported (v : I → G → ℤ) (x : G) (p : I → Prop) : Prop :=
  ∀ i, v i x ≠ 0 → p i

omit [CommGroup G] in
theorem disjoint (v : I → G → ℤ) (x y z : G)
    (p q r c : I → Prop)
    (hx : Supported v x p) (hy : Supported v y q) (hz : Supported v z r)
    (pq : ∀ i, p i → q i → c i) (pr : ∀ i, p i → r i → c i)
    (he : ∀ i, v i x + v i y + v i z = 0) :
    Supported v x c := by
  intro i hi
  by_cases a : v i y = 0
  · have h := he i
    exact pr i (hx i hi) (hz i (by omega))
  · exact pq i (hx i hi) (hy i a)

theorem product_order (v : I → G → ℤ) (vm : ∀ i a b, v i (a*b) = v i a + v i b)
    (x y z : G) (h : x*y*z = 1) (i : I) : v i x + v i y + v i z = 0 := by
  rw [← vm,← vm,h]
  have u := vm i 1 1
  rw [one_mul] at u
  omega

theorem no_separate (v : I → G → ℤ) (vm : ∀ i a b, v i (a*b) = v i a + v i b)
    (x y z : G) (p q r c : I → Prop)
    (hx : Supported v x p) (hy : Supported v y q) (hz : Supported v z r)
    (pq : ∀ i, p i → q i → c i) (pr : ∀ i, p i → r i → c i)
    (nonconstant : ¬ Supported v x c) : x*y*z ≠ 1 :=
  fun h => nonconstant (disjoint v _ _ _ p q r c hx hy hz pq pr (product_order v vm x y z h))

theorem scalar_sign (r f g : k) (hf : f ≠ 0) (hg : g ≠ 0)
    (h : (r*f)*(r*g) = f*g) : r = 1 ∨ r = -1 := by
  have hr : r^2 = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero hf hg)
    linear_combination h
  exact sq_eq_one_iff.mp hr

end BeilinsonSoule.MatchingSupport
