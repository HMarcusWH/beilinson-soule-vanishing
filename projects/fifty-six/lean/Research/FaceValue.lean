module

public import Mathlib.Tactic.Ring
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.Relations


/- Coordinates are the two valuations of an unordered determinant. -/
abbrev V := ℚ × ℚ

def bracket (A B C : V) : ℚ :=
  (A.1-C.1)*(B.2-C.2)-(A.2-C.2)*(B.1-C.1)

def omega (a b c d e f : V) : ℚ :=
  bracket (b+e) (a+f) (c+d)

theorem switch_first (a b c d e f : V) :
    omega a d e b c f = -omega a b c d e f := by
  simp only [omega,bracket,Prod.fst_add,Prod.snd_add]
  ring

theorem switch_middle (a b c d e f : V) :
    omega b a c d f e = -omega a b c d e f := by
  simp only [omega,bracket,Prod.fst_add,Prod.snd_add]
  ring

theorem switch_last (a b c d e f : V) :
    omega a c b e d f = -omega a b c d e f := by
  simp only [omega,bracket,Prod.fst_add,Prod.snd_add]
  ring

theorem change_frame (a b c d e f i j k l t : V) :
    omega (a+i+j+t) (b+i+k+t) (c+i+l+t) (d+j+k+t) (e+j+l+t) (f+k+l+t)
       = omega a b c d e f := by
  simp only [omega,bracket,Prod.fst_add,Prod.snd_add]
  ring

theorem five_faces (a b c d e f g h i j : V) :
    omega e f g h i j - omega b c d h i j + omega a c d f g j -
      omega a b d e g i + omega a b c e f h = 0 := by
  simp only [omega,bracket,Prod.fst_add,Prod.snd_add]
  ring

theorem cross_three :
    omega (0,0) (0,0) (0,0) (0,0) (0,1) (1,0) = -1 := by
  norm_num [omega,bracket]

theorem cross_three_ne :
    omega (0,0) (0,0) (0,0) (0,0) (0,1) (1,0) ≠ 0 := by
  rw [cross_three]
  norm_num

end BeilinsonSoule.Relations
