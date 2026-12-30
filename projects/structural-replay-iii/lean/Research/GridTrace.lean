module

public import Research.GridScale

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Grids

variable {F : Type*} [Field F] {a b c x y z k : F}

theorem scaled_product (hp : a*b*c=x*y*z) (q : F) :
    (q*a)*(q*b)*(q*c)=(q*x)*(q*y)*(q*z) := by
  linear_combination q^3*hp

theorem internal_comp :
    comp (1:F) a b c x y z ↔ (1-a)*(1-b)*(1-c)=(1-x)*(1-y)*(1-z) := by
  simp [comp]

theorem sextet_product (ha : a*b*c=k) (hx : x*y*z=k) :
    (b*c)*(a*c)*(a*b)*x*y*z=k^3 := by
  calc
    _ = (a*b*c)^2*(x*y*z) := by ring
    _ = _ := by rw [ha,hx];ring

theorem weighted_triple (ha : a*b*c=k) (hk : k ≠ 0) :
    k*(x / (b*c) + y / (a*c) + z / (a*b)) = x*a+y*b+z*c := by
  rw [← ha] at hk ⊢
  simp only [mul_ne_zero_iff] at hk
  obtain ⟨⟨u,v⟩,w⟩ := hk
  field_simp

theorem inverse_sum (ha : a*b*c=k) (hk : k ≠ 0) :
    k*(1/a+1/b+1/c) = b*c+a*c+a*b := by
  rw [← ha] at hk ⊢
  simp only [mul_ne_zero_iff] at hk
  obtain ⟨⟨u,v⟩,w⟩ := hk
  field_simp

theorem sextet_trace (ha : a*b*c=k) (hx : x*y*z=k) (hk : k ≠ 0) :
    b*c+a*c+a*b+x+y+z=k*(1/(b*c)+1/(a*c)+1/(a*b)+1/x+1/y+1/z) ↔
      comp 1 a b c x y z := by
  have H := weighted_triple (x := 1) (y := 1) (z := 1) ha hk
  simp only [one_mul] at H
  rw [show 1/(b*c)+1/(a*c)+1/(a*b)+1/x+1/y+1/z =
      (1/(b*c)+1/(a*c)+1/(a*b))+(1/x+1/y+1/z) by ring,
    mul_add, H, inverse_sum hx hk, comp_iff (ha.trans hx.symm) one_ne_zero]
  unfold fstD sndD
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

theorem cross_label (ha : a*b*c=k) (hk : k ≠ 0) (t : F) :
    (b*c)*t/k=t/a := by
  rw [← ha] at hk ⊢
  simp only [mul_ne_zero_iff] at hk
  obtain ⟨⟨u,v⟩,w⟩ := hk
  field_simp

theorem first_internal (ha : a*b*c=k) (hk : k ≠ 0) :
    (a*c)*(a*b)/k=a := by
  rw [← ha] at hk ⊢
  simp only [mul_ne_zero_iff] at hk
  obtain ⟨⟨u,v⟩,w⟩ := hk
  field_simp

theorem second_internal (hx : x*y*z=k) (hk : k ≠ 0) :
    y*z/k=x⁻¹ := by
  rw [← hx] at hk ⊢
  simp only [mul_ne_zero_iff] at hk
  obtain ⟨⟨u,v⟩,w⟩ := hk
  field_simp

theorem rescale_label (q a x : F) (hq : q ≠ 0) : (q*x)/(q*a)=x/a :=
  mul_div_mul_left _ _ hq

theorem ratios_product {d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    1*(a/c)*((d:F))=a*b*(d/(b*c)) := by
  field_simp

theorem ratio_minor {d : F} (ha : a ≠ 0) (hd : a*d=b*c) :
    b/(a/c) = d := by
  rw [div_div_eq_mul_div,div_eq_iff ha,mul_comm d,hd]

end BeilinsonSoule.Grids
