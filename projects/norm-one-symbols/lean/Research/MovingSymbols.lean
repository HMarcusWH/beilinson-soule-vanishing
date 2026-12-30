module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module

/-! Anti-invariant Steinberg relations and their alternating lifts. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.MovingSymbols

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℚ U] [Module ℚ V] [Module ℚ W]

def anti (B : U →ₗ[ℚ] V →ₗ[ℚ] W) (x y : U × V) := B x.1 y.2 - B y.1 x.2

theorem divided_triangle (B : U →ₗ[ℚ] V →ₗ[ℚ] W)
    (n a b : U) (x y : V) :
    B (n-b) y - B (n-a) x - B (n-a-b) (y-x) = anti B (a,x) (b,y) := by
  simp only [anti,map_sub,LinearMap.sub_apply]
  abel

theorem norm_symbol (B : U →ₗ[ℚ] V →ₗ[ℚ] W) (b : U) (x y : V) :
    anti B (0,x+x) (b,y) = -(B b x + B b x) := by
  simp [anti]

theorem flip (B : U →ₗ[ℚ] V →ₗ[ℚ] W) (x y : U × V) :
    anti B y x = -anti B x y := by simp [anti]

theorem invert (B : U →ₗ[ℚ] V →ₗ[ℚ] W) (x y : U × V) :
    anti B (-x) (y-x) = -anti B x y := by
  simp only [anti,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub,
    map_neg,map_sub,LinearMap.neg_apply,LinearMap.sub_apply]
  abel

theorem conjugate (B : U →ₗ[ℚ] V →ₗ[ℚ] W) (a b : U) (x y : V) :
    anti B (a,-x) (b,-y) = -anti B (a,x) (b,y) := by
  simp [anti]
  abel

theorem five (B : U →ₗ[ℚ] V →ₗ[ℚ] W) (x y p q d : U × V) :
    anti B x p - anti B y q + anti B (y-x) (d-x)
      - anti B (y+p-x-q) (d-x-q) + anti B (p-q) (d-q) = 0 := by
  simp only [anti,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  abel

def alt (a b c d e f : V) := (1/6 : ℚ) • (a - b - c + d + e - f)

theorem alt_complement (a b c d e f : V) :
    alt b a d c f e = -alt a b c d e f := by
  unfold alt
  module

theorem alt_inverse (a b c d e f : V) :
    alt c e a f b d = -alt a b c d e f := by
  unfold alt
  module

theorem map_alt (D : V →ₗ[ℚ] W) (a b c d e f : V) (w : W)
    (ha : D a = w) (hb : D b = -w) (hc : D c = -w)
    (hd : D d = w) (he : D e = w) (hf : D f = -w) :
    D (alt a b c d e f) = w := by
  simp only [alt,map_smul,map_add,map_sub,ha,hb,hc,hd,he,hf]
  module

theorem auxiliary (D : V →ₗ[ℚ] W) (w : W) (a b c d : V)
    (h : w - D a + D b - D c + D d = 0) :
    D (a-b+c-d) = w := by
  simp only [map_sub,map_add]
  rw [← sub_eq_zero]
  calc
    _ = -(w - D a + D b - D c + D d) := by abel
    _ = 0 := by rw [h,neg_zero]

theorem distribution (D : V →ₗ[ℚ] W) (a b : V) (h : D b = -(D a + D a)) :
    D (a + (1/2 : ℚ) • b) = 0 := by
  rw [map_add,map_smul,h]
  module

end BeilinsonSoule.MovingSymbols
