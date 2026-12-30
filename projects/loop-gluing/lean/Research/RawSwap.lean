module

public import Research.RawLines

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.RawLift


variable {G V : Type*} [AddCommGroup G] [AddCommGroup V]
variable (f : G → V)

def duplicate (r x : G) : V :=
  f x + f x + f (x+r) + f (x+r) - f (x+x)

theorem duplicate_neg (odd : ∀ s, f (-s) = -f s) {r : G} (hr : -r = r) (s : G) :
    duplicate f r (-s) = -duplicate f r s := by
  unfold duplicate
  have H : -s+r=-(s+r) := by rw [neg_add,hr]
  rw [H,← neg_add,odd,odd,odd]
  abel

theorem swap_formula (odd : ∀ s, f (-s) = -f s) {r : G} (hr : -r = r) (s t : G) :
    fifteen f s (-t) t (-s) 0 r =
    duplicate f r t - duplicate f r s - duplicate f r (t-s) := by
  have H : r-s=-(s+r) := by rw [neg_add,hr];abel
  have I : 0+r-(t+-s)=-((t-s)+r) := by
    rw [neg_add,hr];abel
  have J : s+-t-(0+r)=-((t-s)+r) := by abel
  have U : t+-s-(s+-t)=(t-s)+(t-s) := by abel
  have W : -t- -s=s-t := by abel
  have Y : -t-t=-(t+t) := by abel
  unfold fifteen duplicate
  rw [I,J,U,H,W,Y,sub_neg_eq_add,sub_zero,show t-r=t+r by rw [sub_eq_add_neg,hr],
    sub_zero,show -s-r=-(s+r) by abel,zero_sub,zero_sub,neg_neg,
    sub_neg_eq_add,add_comm r t,turn f odd s t]
  simp only [odd]
  abel

variable {F : Type*} [Field F]

def entry (s t : F) : F := s * (1-t) / (s-t)
def mate (s t : F) : F := (1-t) / (s-t)

theorem entry_mul (s t : F) : entry s t = s * mate s t := by
  unfold entry mate
  rw [mul_div_assoc]

theorem entry_sub (s t : F) (h : s ≠ t) : 1 - entry s t = t * (1 - mate s t) := by
  unfold entry mate
  field_simp [sub_ne_zero.mpr h]
  ring

theorem entry_inv (s t : F) (hs : s ≠ 0) (ht : t ≠ 0) (h : s ≠ t) :
    entry s⁻¹ t⁻¹ = mate s t := by
  unfold entry mate
  have hx : s⁻¹ ≠ t⁻¹ := inv_injective.ne h
  rw [div_eq_div_iff (sub_ne_zero.mpr hx) (sub_ne_zero.mpr h)]
  field_simp
  ring

theorem swap_entries (a b : F) (ha : a ≠ 0) (hb : 1-a ≠ 0) (h : b ≠ a) :
    entry (b/a) ((1-b)/(1-a)) = b ∧ mate (b/a) ((1-b)/(1-a)) = a := by
  have he : b/a - (1-b)/(1-a) ≠ 0 := by
    intro he
    have H := (div_eq_div_iff ha hb).mp (sub_eq_zero.mp he)
    exact h (by linear_combination H)
  have he' : mate (b/a) ((1-b)/(1-a)) = a := by
    unfold mate
    rw [div_eq_iff he]
    field_simp
    ring
  exact ⟨by rw [entry_mul,he',div_mul_cancel₀ _ ha],he'⟩

end BeilinsonSoule.RawLift
