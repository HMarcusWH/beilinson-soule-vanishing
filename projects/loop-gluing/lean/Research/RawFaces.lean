module

public import Mathlib.Tactic.Abel

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.RawLift

variable {G V X : Type*} [AddCommGroup G] [AddCommGroup V]
variable (f : G → V)

/-- The three cross-ratio labels in additive notation for the slope group. -/
def tri (x y z : G) : V := f (z-y) - f (x-y) - f (z-x)

theorem tri_shift (x y z t : G) :
    tri f (x+t) (y+t) (z+t) = tri f x y z := by
  simp [tri]

variable (odd : ∀ s, f (-s) = -f s)

include odd in
theorem turn (x y : G) : f (x-y) = -f (y-x) := by
  rw [← odd, neg_sub]

include odd in
theorem tri_first (x y z : G) : tri f y x z = -tri f x y z := by
  unfold tri
  rw [turn f odd y x]
  abel

include odd in
theorem tri_outer (x y z : G) : tri f z y x = -tri f x y z := by
  unfold tri
  rw [turn f odd x z]
  abel

include odd in
theorem tri_last (x y z : G) : tri f x z y = -tri f x y z := by
  rw [tri_outer f odd y z x,tri_first f odd z y x,tri_outer f odd x y z]
  abel

variable (w : X → X → G) (sym : ∀ a b, w a b = w b a)

def quad (a b c d : X) : V :=
  tri f (w a c + w b d) (w a d + w b c) (w a b + w c d)

theorem quad_change (v : X → X → G) (k : X → G)
    (h : ∀ i j, v i j = w i j + (k i + k j)) (a b c d : X) :
    quad f v a b c d = quad f w a b c d := by
  unfold quad
  rw [← tri_shift f (w a c + w b d) (w a d + w b c) (w a b + w c d)
    (k a + k b + k c + k d)]
  simp only [h]
  congr 1 <;> abel

include odd sym in
theorem quad_first (a b c d : X) : quad f w b a c d = -quad f w a b c d := by
  unfold quad
  rw [sym b a,add_comm (w b c) (w a d),add_comm (w b d) (w a c)]
  exact tri_first f odd _ _ _

include odd sym in
theorem quad_mid (a b c d : X) : quad f w a c b d = -quad f w a b c d := by
  unfold quad
  rw [sym c b]
  exact tri_outer f odd _ _ _

include odd sym in
theorem quad_last (a b c d : X) : quad f w a b d c = -quad f w a b c d := by
  unfold quad
  rw [sym d c]
  exact tri_first f odd _ _ _

variable {V₀ : Type*} [AddCommGroup V₀]
def pent (g : X → X → X → X → V₀) (a b c d e : X) : V₀ :=
  g b c d e - g a c d e + g a b d e - g a b c e + g a b c d

abbrev full := pent (quad f w)

include odd sym in
theorem full_swap01 (a b c d e : X) : full f w b a c d e = -full f w a b c d e := by
  unfold full pent
  rw [quad_first f odd w sym a b d e,quad_first f odd w sym a b c e,
    quad_first f odd w sym a b c d]
  abel

include odd sym in
theorem full_swap12 (a b c d e : X) : full f w a c b d e = -full f w a b c d e := by
  unfold full pent
  rw [quad_first f odd w sym b c d e,quad_mid f odd w sym a b c e,quad_mid f odd w sym a b c d]
  abel

include odd sym in
theorem full_swap23 (a b c d e : X) : full f w a b d c e = -full f w a b c d e := by
  unfold full pent
  rw [quad_mid f odd w sym b c d e,quad_mid f odd w sym a c d e,quad_last f odd w sym a b c d]
  abel

include odd sym in
theorem full_swap34 (a b c d e : X) : full f w a b c e d = -full f w a b c d e := by
  unfold full pent
  rw [quad_last f odd w sym b c d e,quad_last f odd w sym a c d e,
    quad_last f odd w sym a b d e]
  abel

theorem six_faces (g : X → X → X → X → V₀) (a b c d e r : X) :
    pent g b c d e r - pent g a c d e r + pent g a b d e r -
    pent g a b c e r + pent g a b c d r - pent g a b c d e = 0 := by
  unfold pent
  abel

end BeilinsonSoule.RawLift
