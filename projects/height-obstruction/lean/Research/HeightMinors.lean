module

public import Research.HeightJacobian

/-! Four minors of the equal-height system and a common coefficient. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace BeilinsonSoule.Height

variable {F : Type*} [Field F]

abbrev Col (F : Type*) := Fin 3 → F
abbrev Frame (F : Type*) [Field F] := Fin 3 → Derivation ℤ F F

def det (x y z : Col F) : F :=
    x 0 * (y 1*z 2 - y 2*z 1) - x 1*(y 0*z 2 - y 2*z 0) +
    x 2*(y 0*z 1 - y 1*z 0)

def logcol (D : Frame F) (x : F) : Col F := fun i => dl (D i) x

def jac (D : Frame F) (x y z : F) := det (logcol D x) (logcol D y) (logcol D z)

theorem swap (D : Frame F) (x y z : F) : jac D y x z = -jac D x y z := by
  unfold jac det
  ring

theorem scale (x y z : Col F) (a b c : F) :
    det (fun i => a*x i) (fun i => b*y i) (fun i => c*z i) = a*b*c*det x y z := by
  unfold det
  ring

theorem expand (x y z u : Col F) (a b c : F) :
    det (fun i => x i+a*u i) (fun i => y i+b*u i) (fun i => z i+c*u i) =
    det x y z + a*det u y z + b*det x u z + c*det x y u := by
  unfold det
  ring

theorem factor_log (D : Frame F) (x : F) (hx : x ≠ 0) (hg : gp x ≠ 0) :
    logcol D x = fun i => (g x / (x*gp x))*logcol D (g x) i :=
  funext fun i => g_dl (D i) x hx hg

theorem factor_jac (D : Frame F) (x y z : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxg : gp x ≠ 0) (hyg : gp y ≠ 0) (hzg : gp z ≠ 0) :
    jac D x y z = (g x / (x*gp x)) * (g y / (y*gp y)) * (g z / (z*gp z)) *
      jac D (g x) (g y) (g z) := by
  unfold jac
  rw [factor_log D x hx hxg, factor_log D y hy hyg, factor_log D z hz hzg, scale]

structure Minors (D : Frame F) (x y t z θ : F) : Prop where
  abc : jac D x y t = grad z t * θ
  abd : jac D x y z = -grad t z * θ
  cda : jac D t z x = -grad y x * θ
  cdb : jac D t z y = grad x y * θ

theorem Minors.right {D : Frame F} {x y t z θ : F} (h : Minors D x y t z θ) :
    Minors D x y z t (-θ) := by
  constructor
  · rw [h.abd]; ring
  · rw [h.abc]; ring
  · rw [swap D t z x,h.cda]; ring
  · rw [swap D t z y,h.cdb]; ring

theorem Minors.exchange {D : Frame F} {x y t z θ : F} (h : Minors D x y t z θ) :
    Minors D t z x y (-θ) := by
  constructor
  · rw [h.cda]; ring
  · rw [h.cdb]; ring
  · rw [h.abc]; ring
  · rw [h.abd]; ring

theorem fourth_column (X Y R S : Col F) (p q r s : F)
    (h : ∀ i, p*X i+q*Y i = r*R i+s*S i) :
    s*det X Y S = -r*det X Y R ∧
    s*det R S X = -q*det X Y R ∧
    s*det R S Y = p*det X Y R := by
  have e (i : Fin 3) : s*S i = p*X i + q*Y i - r*R i := by
    rw [h];ring
  have a : ∀ A B : Col F, s*det A B S =
      det A B (fun i => p*X i + q*Y i - r*R i) := by
    intro A B
    simp_rw [← e]
    unfold det
    ring
  have b (C : Col F) : s*det R S C =
      det R (fun i => p*X i + q*Y i - r*R i) C := by
    simp_rw [← e]
    unfold det
    ring
  rw [a,b,b]
  unfold det
  constructor
  · ring
  constructor <;> ring

theorem make_minors (D : Frame F) {x y t z : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (ht0 : t ≠ 0) (hz : z ≠ 0)
    (he : ht x y = ht t z) (hs : grad z t ≠ 0) :
    Minors D x y t z (jac D x y t / grad z t) := by
  have a (i : Fin 3) : grad x y * logcol D x i + grad y x * logcol D y i =
      grad t z * logcol D t i + grad z t * logcol D z i := by
    unfold logcol
    rw [← on_ht _ _ _ hx hy, ← on_ht _ _ _ ht0 hz, he]
  obtain ⟨b,c,d⟩ := fourth_column _ _ _ _ _ _ _ _ a
  constructor
  · exact (mul_div_cancel₀ _ hs).symm
  · rw [← mul_div_assoc, eq_div_iff hs, mul_comm]
    exact b
  · rw [← mul_div_assoc, eq_div_iff hs, mul_comm]
    exact c
  · rw [← mul_div_assoc, eq_div_iff hs, mul_comm]
    exact d

end BeilinsonSoule.Height
