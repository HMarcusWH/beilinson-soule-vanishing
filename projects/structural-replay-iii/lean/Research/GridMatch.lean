module

public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Grids

variable {G : Type*} [AddCommGroup G]
variable {a b c d e f g h i : G}

/-- A grid in the ordinary order. Each perfect matching is zero in additive notation. -/
def Match (a b c d e f g h i : G) : Prop :=
  a+e+i=0 ∧ b+f+g=0 ∧ c+d+h=0 ∧ c+e+g=0 ∧ a+f+h=0 ∧ b+d+i=0

theorem match_recovers (H : Match a b c d e f g h i) :
    e=b-(a-d) ∧ f=c-(a-d) ∧ h=b-(a-g) ∧ i=c-(a-g) ∧
    0+(a-d)+(a-g)=a+b+c := by
  obtain ⟨A,B,C,D,E,F⟩ := H
  have he : a+e=b+d := add_right_cancel (A.trans F.symm)
  have hf : a+f=c+d := add_right_cancel (E.trans C.symm)
  have hu : b+g=a+h := by
    apply add_right_cancel (b := f)
    calc
      _ = b+f+g := by abel
      _ = a+f+h := B.trans E.symm
      _ = _ := by abel
  have hv : a+i=c+g := by
    apply add_right_cancel (b := e)
    calc
      _ = a+e+i := by abel
      _ = c+e+g := A.trans D.symm
      _ = _ := by abel
  have hx : e=b-(a-d) := by
    rw [show b-(a-d) = (b+d)-a by abel, ← he]
    abel
  refine ⟨hx, ?_, ?_, ?_, ?_⟩
  · rw [show c-(a-d) = (c+d)-a by abel, ← hf]
    abel
  · rw [show b-(a-g) = (b+g)-a by abel, hu]
    abel
  · rw [show c-(a-g) = (c+g)-a by abel, ← hv]
    abel
  · rw [hx] at D
    calc
      _ = a+b+c-(c+(b-(a-d))+g) := by abel
      _ = _ := by rw [D, sub_zero]

theorem match_make {x y z u v w : G} (hp : u+v+w=x+y+z) :
    Match (x-u) (y-u) (z-u) (x-v) (y-v) (z-v) (x-w) (y-w) (z-w) := by
  suffices hh : x+y+z-(u+v+w)=0 by
    unfold Match
    rw [← hh]
    exact ⟨by abel, by abel, by abel, by abel, by abel, by abel⟩
  rw [hp, sub_self]

theorem match_unique {x y z u v w : G}
    (h₁ : a=x-u) (h₂ : b=y-u) (h₃ : c=z-u) (h₄ : d=x-v) (h₅ : g=x-w) :
    x=a+u ∧ y=b+u ∧ z=c+u ∧ v=(a-d)+u ∧ w=(a-g)+u := by
  rw [h₁,h₂,h₃,h₄,h₅]
  exact ⟨by abel, by abel, by abel, by abel, by abel⟩

theorem two_rows (ha : a+e+i=0) (hb : b+f+g=0) :
    Match a b (-(e+g)) (-(b+i)) e f g (-(a+f)) i := by
  unfold Match
  refine ⟨ha,hb,?_,by abel,by abel,by abel⟩
  calc
    _ = -(a+e+i)-(b+f+g) := by abel
    _ = 0 := by rw [ha,hb,neg_zero,sub_zero]

theorem third_row_forced (H : Match a b c d e f g h i) :
    c=-(e+g) ∧ d=-(b+i) ∧ h=-(a+f) := by
  obtain ⟨_,_,_,D,E,F⟩ := H
  refine ⟨eq_neg_of_add_eq_zero_left ?_,eq_neg_of_add_eq_zero_left ?_,
    eq_neg_of_add_eq_zero_left ?_⟩
  · rwa [← add_assoc]
  · rwa [← add_assoc, add_comm d b]
  · rwa [add_comm]

end BeilinsonSoule.Grids
