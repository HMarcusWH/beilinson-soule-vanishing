module

public import Research.SixLabels

/-! A coordinate of degree one and inversion. The coefficient cannot
vanish on an admissible configuration when a single slope is missing. -/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.LinearSlot

open BeilinsonSoule.SixLabels

variable {k : Type} [Field k]

def lin (a c b d f : k) := f*(a+c-b-d)+b*d-a*c
def base (a c b d f : k) := a*c*(b+d)-b*d*(a+c)+f*(b*d-a*c)

theorem split (a c b d f g : k) :
    col a c b d f g = base a c b d f + g * lin a c b d f := by
  unfold base lin col
  ring

theorem determinant (a c b d f : k) :
    lin a c b d f*(b*d-a*c) - base a c b d f*(a+c-b-d) =
    (a-b)*(a-d)*(c-b)*(c-d) := by
  unfold base lin
  ring

theorem lin_ne_zero (a c b d f g : k) (hab : a ≠ b) (had : a ≠ d)
    (hcb : c ≠ b) (hcd : c ≠ d) (he : col a c b d f g = 0) :
    lin a c b d f ≠ 0 := by
  intro hl
  have hb : base a c b d f = 0 := by simpa [split, hl] using he
  have hd := determinant a c b d f
  rw [hl,hb,zero_mul,zero_mul,sub_zero] at hd
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab)
    (sub_ne_zero.mpr had)) (sub_ne_zero.mpr hcb)) (sub_ne_zero.mpr hcd) hd.symm

theorem solution (A B t : k) (hB : B ≠ 0) :
    A+B*t = 0 ↔ t = -A/B := by
  rw [eq_div_iff hB,mul_comm t B]
  exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

theorem recover (a c b d f g : k) (hab : a ≠ b) (had : a ≠ d)
    (hcb : c ≠ b) (hcd : c ≠ d) (he : col a c b d f g = 0) :
    g = -(base a c b d f)/(lin a c b d f) := by
  apply (solution _ _ _ (lin_ne_zero _ _ _ _ _ _ hab had hcb hcd he)).mp
  rwa [mul_comm _ g, ← split]

theorem reciprocal (a c b d f g : k)
    (ha : a ≠ 0) (hc : c ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) :
    col a⁻¹ c⁻¹ b⁻¹ d⁻¹ f⁻¹ g⁻¹ =
    -(col a c b d f g)/(a*c*b*d*f*g) := by
  unfold col
  field_simp
  ring

theorem slot_zero (A B t : k) (hA : A ≠ 0) (ht : A+B*t = 0) : t ≠ 0 := by
  intro e
  apply hA
  simpa [e] using ht

theorem odd_solution (σ : k →+* k) (A B s t : k) (ha : A ≠ 0) (hb : B ≠ 0)
    (hs : s ≠ 0) (h1 : σ A = s*B) (h2 : σ B = s*A)
    (ht : A+B*t = 0) : σ t = t⁻¹ := by
  rw [(solution A B t hb).mp ht,map_div₀,map_neg,h1,h2]
  field_simp

theorem slot_value {E : Type} [Field E] (a b t : E) (hb : b ≠ 0) (h : a+b*t = 0) :
    -a/b = t := ((solution a b t hb).mp h).symm

end BeilinsonSoule.LinearSlot
