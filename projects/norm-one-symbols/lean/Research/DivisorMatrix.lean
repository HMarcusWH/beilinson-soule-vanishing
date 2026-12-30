module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel

/-!
Right inverse for the divisor matrix.  An unpaired row at the fixed point
occurs only in odd characteristic.  All coefficients are rational in both cases.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.DivisorMatrix

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module ℚ V] [Module ℚ W]

theorem fixed (D : V →ₗ[ℚ] W) (p m : V) (x y : W)
    (hp : D p = -x) (hm : D m = y-x) : D (m-p) = y := by
  rw [map_sub,hp,hm]
  abel

theorem diagonal (D : V →ₗ[ℚ] W) (p : V) (x : W)
    (hp : D p = -x) : D (-p) = x := by rw [map_neg,hp,neg_neg]

def mix (p m b : V) := b - (1/2 : ℚ) • (p+m)
def swap (p m b : V) := b - (1/2 : ℚ) • (p-m)

theorem off_diagonal (D : V →ₗ[ℚ] W) (p m a b : V) (x y : W)
    (hp : D p = D a + D b - x - y)
    (hm : D m = D a - D b - x + y) :
    D (mix p m a) = x ∧ D (swap p m b) = y := by
  dsimp [mix,swap]
  constructor <;> simp only [map_add,map_sub,map_smul,hp,hm] <;> module

theorem unique_pair (c d x y : ℚ) (hp : c+d = -x) (hm : c-d = -y) :
    c = -(x+y)/2 ∧ d = -(x-y)/2 := by
  rw [show x = -(c+d) by rw [hp,neg_neg],show y = -(c-d) by rw [hm,neg_neg]]
  constructor <;> ring

variable {I : Type} [Fintype I] [DecidableEq I]

def sectionOf (L : I → V) : (I → ℚ) →ₗ[ℚ] V where
  toFun := fun x => ∑ i, x i • L i
  map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro c x; simp [Finset.smul_sum,mul_smul]

theorem right_inverse (A : V →ₗ[ℚ] I → ℚ) (L : I → V)
    (h : ∀ i j, A (L i) j = if i = j then 1 else 0)
    (x : I → ℚ) : A (sectionOf L x) = x := by
  ext j
  change A (∑ i, x i • L i) j = x j
  rw [map_sum,Finset.sum_apply]
  simp [map_smul,h]

def residual (D : V →ₗ[ℚ] W) (s : W →ₗ[ℚ] V) :=
  (LinearMap.id : V →ₗ[ℚ] V) - s.comp D

theorem residual_ker (D : V →ₗ[ℚ] W) (s : W →ₗ[ℚ] V)
    (h : ∀ x, D (s x) = x) (v : V) : D (residual D s v) = 0 := by
  change D (v-s (D v)) = 0
  rw [map_sub,h,sub_self]

theorem on_ker (D : V →ₗ[ℚ] W) (s : W →ₗ[ℚ] V)
    (v : V) (h : D v = 0) : residual D s v = v := by
  change v - s (D v) = v
  rw [h,map_zero,sub_zero]

theorem factors (D : V →ₗ[ℚ] W) (s : W →ₗ[ℚ] V)
    (h : ∀ x, D (s x) = x) (x y : W) (e : s x = s y) : x = y := by
  exact (h x).symm.trans ((congrArg D e).trans (h y))

theorem correction_unique (D : V →ₗ[ℚ] W) (s : W →ₗ[ℚ] V)
    (h : ∀ x, D (s x) = x) (v : V) (w : W) (e : D (v - s w) = 0) :
    w = D v := by
  rw [map_sub,h,sub_eq_zero] at e
  exact e.symm

omit [DecidableEq I] in
theorem finite_rows (D : V →ₗ[ℚ] W) (s : W →ₗ[ℚ] V)
    (f : I → V) (a : I → ℚ) (e : D (∑ i, a i • f i) = 0) :
    ∑ i, a i • residual D s (f i) = ∑ i, a i • f i := by
  simpa only [map_sum,map_smul] using on_ker D s (∑ i, a i • f i) e

theorem detect {Z : Type} [AddCommGroup Z] [Module ℚ Z]
    (Δ : V →ₗ[ℚ] W) (A : W →ₗ[ℚ] Z)
    (kill : ∀ w ∈ LinearMap.range Δ, A w = 0 → w = 0)
    (x : V) : A (Δ x) = 0 ↔ Δ x = 0 := by
  exact ⟨kill _ ⟨x,rfl⟩,fun h => by rw [h,map_zero]⟩

end BeilinsonSoule.DivisorMatrix
