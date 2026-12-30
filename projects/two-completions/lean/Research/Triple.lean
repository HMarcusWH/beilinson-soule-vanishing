module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! The two alternatives at a projected triple. The remaining roots are at
distances s and t from the active root. The inactive coordinates are
(X,H) and (Y,K), and the active vector in the chosen frame is (-1,0). -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.Triple

variable {k : Type} [Field k]

def cross (x y h k' : k) := x*k' - y*h

def offset (s t X Y H K : k) := cross (s*X) (t*Y) H K

theorem independence (s t X Y H K d : k) :
    cross (s*X-d*H) (t*Y-d*K) H K = offset s t X Y H K := by
  dsimp [offset,cross]
  ring

theorem scale (s t X Y H K r : k) :
    offset s t (X+r*H) (Y+r*K) H K = offset s t X Y H K + (s-t)*H*K*r := by
  dsimp [offset,cross]
  ring

theorem move (s t X Y H K d : k) :
    cross (H + (s*X-d*H)) (K + (t*Y-d*K)) H K = offset s t X Y H K := by
  dsimp [offset,cross]
  ring

theorem lift (s H X d : k) (hs : s ≠ 0) :
    (s*X-d*H)/s + d*(H/s) = X ∧ s*(H/s) = H := by
  constructor <;> field_simp
  ring

theorem row_relation (X Y H K : k) (nz : H ≠ 0 ∨ K ≠ 0) :
    cross X Y H K = 0 ↔ ∃ r : k, X = r*H ∧ Y = r*K := by
  dsimp [cross]
  constructor
  · intro h
    rcases nz with hH | hK
    · refine ⟨X/H, by field_simp, ?_⟩
      field_simp
      linear_combination -h
    · refine ⟨Y/K, ?_, by field_simp⟩
      field_simp
      linear_combination h
  · rintro ⟨r,rfl,rfl⟩
    ring

theorem good (s t X Y H K d : k) (nz : H ≠ 0 ∨ K ≠ 0)
    (h : offset s t X Y H K ≠ 0) :
    ¬ ∃ r : k, H + (s*X-d*H) = r*H ∧ K + (t*Y-d*K) = r*K := by
  rw [← row_relation _ _ _ _ nz, move]
  exact h

theorem parallel (s t X Y H K : k)
    (e : s ≠ t) (hK : K ≠ 0)
    (h : cross X Y H K = 0) (hx : X ≠ 0) :
    offset s t X Y H K ≠ 0 := by
  have E : offset s t X Y H K = (s-t)*X*K + t*cross X Y H K := by
    dsimp [offset,cross]; ring
  rw [E,h,mul_zero,add_zero]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr e) hx) hK

theorem pivot (s t X Y H K : k) (hs : s ≠ 0) (ht : t ≠ 0)
    (ex : X ≠ 0 ∨ H ≠ 0) (ey : Y ≠ 0 ∨ K ≠ 0) (nz : H ≠ 0 ∨ K ≠ 0)
    (h : offset s t X Y H K = 0) :
    H ≠ 0 ∧ K ≠ 0 := by
  dsimp [offset,cross] at h
  constructor
  · intro e
    rw [e,mul_zero,sub_zero] at h
    exact mul_ne_zero (mul_ne_zero hs (ex.resolve_right (not_not.mpr e)))
      (nz.resolve_left (not_not.mpr e)) h
  · intro e
    rw [e,mul_zero,zero_sub,neg_eq_zero] at h
    exact mul_ne_zero (mul_ne_zero ht (ey.resolve_right (not_not.mpr e)))
      (nz.resolve_right (not_not.mpr e)) h

theorem exceptional (s t X Y H K : k) (hs : s ≠ 0) (ht : t ≠ 0)
    (ex : X ≠ 0 ∨ H ≠ 0) (ey : Y ≠ 0 ∨ K ≠ 0) (nz : H ≠ 0 ∨ K ≠ 0)
    (h : offset s t X Y H K = 0) :
    H ≠ 0 ∧ K ≠ 0 ∧ ∃ b : k, X = b*H/s ∧ Y = b*K/t := by
  have he := pivot s t X Y H K hs ht ex ey nz h
  obtain ⟨b,hb,hc⟩ := (row_relation _ _ _ _ nz).mp h
  refine ⟨he.1,he.2,b,?_,?_⟩
  · rw [← hb]
    field_simp
  · rw [← hc]
    field_simp

theorem unique (s X H : k) (hs : s ≠ 0) (hH : H ≠ 0) {a b : k}
    (h : X = a*H/s) (h' : X = b*H/s) : a = b := by
  exact mul_right_cancel₀ hH (div_left_inj' hs |>.mp (h.symm.trans h'))

theorem three_lines (s t b H K : k) (hs : s ≠ 0) (ht : t ≠ 0)
    (e : s ≠ t) (hH : H ≠ 0) (hK : K ≠ 0) (hb : b ≠ 0) :
    cross (b*H/s) (b*K/t) H K ≠ 0 := by
  have h : cross (b*H/s) (b*K/t) H K = b*H*K*(t-s)/(s*t) := by
    dsimp [cross]
    field_simp
  rw [h]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hH) hK)
    (sub_ne_zero.mpr (Ne.symm e))) (mul_ne_zero hs ht)

theorem second (b H t : k) (hb : b ≠ 0) :
    (-1/(-b))*(-b) = -1 ∧
    b*H*(1/b) = H ∧ (b*H/((-b)*t))*(-b) = b*H/t := by
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem collapse (X Y H K : k) (h : cross X Y H K = 0)
    (hx : X = 0) (hH : H ≠ 0) : Y = 0 := by
  dsimp [cross] at h
  rw [hx,zero_mul,zero_sub,neg_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_right hH

theorem collapsed (s t H K : k) (e : s ≠ t)
    (hH : H ≠ 0) (hK : K ≠ 0) :
    offset s t H K H K ≠ 0 := by
  rw [show offset s t H K H K = (s-t)*H*K by dsimp [offset,cross]; ring]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr e) hH) hK

end BeilinsonSoule.Triple
