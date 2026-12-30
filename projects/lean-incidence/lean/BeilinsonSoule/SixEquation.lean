module

public import BeilinsonSoule.SixLabels

/-!
The scalar equation in multiplicative coordinates. On the norm-one
group the inverse is the conjugate, so zero defect says that the
sum of all six entries is fixed by conjugation.
-/

@[expose] public section

namespace BeilinsonSoule.Six

variable {F : Type*} [Field F]

def prod (x : Labels F) := x.a*x.b*x.c*x.d*x.e*x.f

def defect (x : Labels F) :=
  x.a⁻¹ + x.b⁻¹ + x.c⁻¹ + x.d⁻¹ + x.e⁻¹ + x.f⁻¹ -
    (x.a+x.b+x.c+x.d+x.e+x.f)

def ratios (x : Labels F) : Chart F :=
  ⟨x.a*x.b, (x.c*x.e)⁻¹, (x.c*x.d)⁻¹, x.a*x.f, x.a/x.c⟩

def collinear (t : Chart F) :=
  t.A*(1-t.C)*(t.B-t.D) - t.B*(1-t.D)*(t.A-t.C) -
    t.E*((1-t.C)*(t.B-t.D) - (1-t.D)*(t.A-t.C))

def vertex (a c : F) := a*(1-c)/(a-c)
def dual (a c : F) := (1-c)/(a-c)

theorem vertex_one (a c : F) (ne : a ≠ c) :
    1-vertex a c = c*(1-dual a c) := by
  unfold vertex dual
  field_simp [sub_ne_zero.mpr ne]
  ring

theorem vertex_zero (a c : F) : vertex a c = a * dual a c := by
  unfold vertex dual
  rw [mul_div_assoc]

theorem chord (t : Chart F) (ac : t.A ≠ t.C) (bd : t.B ≠ t.D) :
    collinear t = 0 ↔
      vertex t.A t.C - vertex t.B t.D = t.E*(dual t.A t.C - dual t.B t.D) := by
  unfold collinear vertex dual
  rw [sub_eq_zero]
  field_simp [sub_ne_zero.mpr ac, sub_ne_zero.mpr bd]

theorem last_label (a b c d e f : F) (h : a*b*c*d*e*f = 1) :
    f = (a*b*c*d*e)⁻¹ := by
  exact eq_inv_of_mul_eq_one_right h

set_option maxHeartbeats 1500000 in
theorem polarized (x : Labels F) (one : prod x = 1) :
    collinear (ratios x) =
      x.a * (ratios x).B * (ratios x).C * defect x := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  simp only [prod] at one
  have nz : a*b*c*d*e*f ≠ 0 := by rw [one]; exact one_ne_zero
  simp only [ne_eq, mul_eq_zero, not_or] at nz
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,_⟩ := nz
  simp only [collinear, ratios, defect, last_label a b c d e f one]
  field_simp
  ring

theorem equation (x : Labels F) (one : prod x = 1) :
    collinear (ratios x) = 0 ↔ defect x = 0 := by
  have nz : prod x ≠ 0 := by rw [one]; exact one_ne_zero
  simp only [prod, ne_eq, mul_eq_zero, not_or] at nz
  obtain ⟨⟨⟨⟨⟨ha,_⟩,hc⟩,hd⟩,he⟩,_⟩ := nz
  rw [polarized x one]
  simp [ratios,ha,hc,hd,he]

def frame (x : Labels F) : Labels F :=
  ⟨x.a,x.b,x.d⁻¹,x.c⁻¹,x.a*x.b*x.e,x.a*x.b*x.f⟩

def circleDet (x : Labels F) :=
  (x.e*x.f-x.c*x.d)*(x.a+x.b) + (x.a*x.b-x.e*x.f)*(x.c+x.d) +
  (x.c*x.d-x.a*x.b)*(x.e+x.f)

set_option maxHeartbeats 1000000 in
theorem three_pairs (x : Labels F) (one : prod x = 1) :
    circleDet (frame x) = -(x.a*x.b/(x.c*x.d)) * defect x := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  simp only [prod] at one
  have nz : a*b*c*d*e*f ≠ 0 := by rw [one]; exact one_ne_zero
  simp only [ne_eq, mul_eq_zero, not_or] at nz
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,_⟩ := nz
  simp only [circleDet, frame, defect, last_label a b c d e f one]
  field_simp
  ring

theorem from_line (z : Labels F) (u v : F) (a : z.a+z.b = u+v*(z.a*z.b))
    (b : z.c+z.d = u+v*(z.c*z.d)) (c : z.e+z.f = u+v*(z.e*z.f)) :
    circleDet z = 0 := by
  rw [circleDet, a, b, c]
  ring

end BeilinsonSoule.Six
