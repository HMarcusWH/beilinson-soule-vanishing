module

public import Research.RawLines

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.RawLift


variable {F V : Type*} [Field F] [AddCommGroup V]
variable (h a b s k : F)

def top := 1 + h - a⁻¹ - b⁻¹ + (1-h*a*b)*s
def denom := (1+h⁻¹-a-b)*s + 1 - (h*a*b)⁻¹
def auxK := s * top h a b s / denom h a b s

theorem aux_det (hh : h ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    (1-h*a*b)*(1-(h*a*b)⁻¹)-(1+h-a⁻¹-b⁻¹)*(1+h⁻¹-a-b) =
    -((a-1)*(b-1)*(a*h-1)*(b*h-1))/(a*b*h) := by
  field_simp
  ring

theorem top_bar (hs : s ≠ 0) :
    top h⁻¹ a⁻¹ b⁻¹ s⁻¹ = denom h a b s / s := by
  unfold top denom
  simp only [inv_inv, mul_inv]
  field_simp
  ring

theorem denom_bar (hs : s ≠ 0) :
    denom h⁻¹ a⁻¹ b⁻¹ s⁻¹ = top h a b s / s := by
  have eq := top_bar h⁻¹ a⁻¹ b⁻¹ s⁻¹ (inv_ne_zero hs)
  rw [inv_inv,inv_inv,inv_inv,inv_inv, div_inv_eq_mul] at eq
  exact (eq_div_iff hs).mpr eq.symm

theorem aux_bar (hs : s ≠ 0) :
    auxK h⁻¹ a⁻¹ b⁻¹ s⁻¹ = (auxK h a b s)⁻¹ := by
  unfold auxK
  rw [top_bar _ _ _ _ hs,denom_bar _ _ _ _ hs]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  field_simp

theorem aux_product (hh : h ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) :
    h * 1 * (a*k) * (b*k) * s * (k/(h*a*b*s)) = k^3 := by
  field_simp

theorem aux_trace_linear (hh : h ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0)
    (hk : k ≠ 0) :
    (h+1+a*k+b*k+s+k/(h*a*b*s)) -
    k*(h⁻¹+1+(a*k)⁻¹+(b*k)⁻¹+s⁻¹+(k/(h*a*b*s))⁻¹) =
      top h a b s - k * denom h a b s / s := by
  unfold top denom
  field_simp
  ring

theorem aux_trace (hh : h ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0)
    (hk : k ≠ 0) (hd : denom h a b s ≠ 0) (he : k = auxK h a b s) :
    h+1+a*k+b*k+s+k/(h*a*b*s) =
    k*(h⁻¹+1+(a*k)⁻¹+(b*k)⁻¹+s⁻¹+(k/(h*a*b*s))⁻¹) := by
  rw [← sub_eq_zero,aux_trace_linear h a b s k hh ha hb hs hk,sub_eq_zero]
  have hx := (eq_div_iff hd).mp he
  rw [hx,mul_comm, mul_div_cancel_right₀ _ hs]

theorem selected_labels (hk : k ≠ 0) :
    h*(a*k)/k=h*a ∧ h*(b*k)/k=h*b ∧ 1*(a*k)/k=a ∧ 1*(b*k)/k=b := by
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp

def four (f : F → F → F → F → F → F → V) : V :=
  -(f h (a*k) s 1 (b*k) (k/(h*a*b*s))) +
  f 1 (a*k) s h (b*k) (k/(h*a*b*s)) +
  f h (b*k) s 1 (a*k) (k/(h*a*b*s)) -
  f 1 (b*k) s h (a*k) (k/(h*a*b*s))

theorem four_relative (f : F → F → F → F → F → F → V) : four 1 a b s k f=0 := by
  unfold four
  abel

theorem four_total (f : F → F → F → F → F → F → V)
    (hs : ∀ a b c d e g, f a b c d e g = f d b c a e g) :
    four h a b s k f=0 := by
  unfold four
  rw [hs h (a*k),hs h (b*k)]
  abel

def nine (f : F → V) (x y z p q r : F) : V :=
  f (x*p/k)+f (x*q/k)+f (x*r/k)+f (y*p/k)+f (y*q/k)+f (y*r/k)+
  f (z*p/k)+f (z*q/k)+f (z*r/k)

theorem four_cross (f : F → V) (hk : k ≠ 0) :
    four h a b s k (nine k f) =
     (f (h*a)-f a-(f (h*b)-f b))+(f (h*a)-f a-(f (h*b)-f b)) := by
  obtain ⟨u,v,w,x⟩ := selected_labels h a b k hk
  unfold four nine
  simp only [mul_comm (a*k) 1,mul_comm (b*k) 1,mul_comm (a*k) h,mul_comm (b*k) h,
    mul_comm (a*k) (b*k),mul_comm 1 h,u,v,w,x]
  abel

end BeilinsonSoule.RawLift
