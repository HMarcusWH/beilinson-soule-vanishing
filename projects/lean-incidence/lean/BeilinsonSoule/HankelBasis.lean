module

public import BeilinsonSoule.UnshufflePrism
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
A finite Hankel test. Matrix rank at most r is expressed by factoring each
entry as a row applied to a column in dimension at most r. The only words
read by Fits have length at most twice the indicated depth.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Hankel

open Module WordTests
universe u

variable {F : Type u} [Field F] {α β : Type}

def Entries {V : Type u} [AddCommGroup V] [Module F V] (f : List α → F) (n : ℕ)
    (row : List α → V →ₗ[F] F) (col : List α → V) : Prop :=
  ∀ x y, x.length ≤ n → y.length ≤ n → row x (col y) = f (x ++ y)

def Fits (f : List α → F) (n r : ℕ) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module F V) (_ : FiniteDimensional F V)
    (_ : finrank F V ≤ r) (row : List α → V →ₗ[F] F) (col : List α → V),
    Entries f n row col

def Realizes (f : List α → F) (r : ℕ) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module F V) (_ : FiniteDimensional F V)
    (_ : finrank F V ≤ r) (d : α → End F V) (x : V) (e : V →ₗ[F] F),
    ∀ w, f w = e (run d x w)

variable {f g : List α → F} {n r k : ℕ}
    {V : Type u} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem Realizes.finite (h : Realizes f r) : Unshuffle.FiniteWord f := by
  obtain ⟨V,add,mod,fd,_,d,x,e,p⟩ := h
  exact ⟨V,add,mod,fd,d,x,e,p⟩

theorem Realizes.fits (h : Realizes f r) (n : ℕ) : Fits f n r := by
  obtain ⟨V,add,mod,fd,le,d,x,e,p⟩ := h
  refine ⟨V,add,mod,fd,le,fun w => e.comp (Unshuffle.mat d w),fun w => run d x w,?_⟩
  intro u v _ _
  rw [p, ← Unshuffle.matRun, Unshuffle.matApp, End.mul_apply, Unshuffle.matRun d x v]
  rfl

theorem Fits.mono (h : Fits f n r) {i j : ℕ} (a : i ≤ n) (b : r ≤ j) :
    Fits f i j := by
  obtain ⟨V,add,mod,fd,le,row,col,p⟩ := h
  exact ⟨V,add,mod,fd,le.trans b,row,col,
    fun x y hx hy => p x y (hx.trans a) (hy.trans a)⟩

abbrev Short (α : Type) (n : ℕ) := {w : List α // w.length ≤ n}

variable {row : List α → V →ₗ[F] F} {col : List α → V}

def observe (row : List α → V →ₗ[F] F) (n : ℕ) : V →ₗ[F] (Short α n → F) :=
  LinearMap.pi fun i => row i.val

def combine (F : Type u) [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    (col : List α → V) (n : ℕ) : (Short α n →₀ F) →ₗ[F] V :=
  Finsupp.linearCombination F (fun i => col i.val)

theorem spanFit (h : Entries f n row col) :
    Fits f n (finrank F (LinearMap.range (combine F col n))) := by
  classical
  let S := LinearMap.range (combine F col n)
  have hc (w : List α) (e : w.length ≤ n) : col w ∈ S := by
    refine ⟨Finsupp.single ⟨w,e⟩ 1,?_⟩
    simp [combine]
  refine ⟨S, inferInstance, inferInstance, inferInstance, le_rfl,
    fun w => (row w).comp S.subtype, fun w => if e : w.length ≤ n then ⟨col w,hc w e⟩
      else 0, ?_⟩
  intro x y hx hy
  simp only [hy, dite_true]
  exact h x y hx hy

theorem observeFit (h : Entries f n row col) :
    Fits f n (finrank F (LinearMap.range (observe row n))) := by
  let m := observe row n
  let S := LinearMap.range m
  let obs (w : List α) (e : w.length ≤ n) : S →ₗ[F] F :=
    (LinearMap.proj (φ := fun _ : Short α n => F) ⟨w,e⟩).comp S.subtype
  refine ⟨S, inferInstance, inferInstance, inferInstance, le_rfl,
    fun w => if e : w.length ≤ n then obs w e else 0, fun w => m.rangeRestrict (col w),
    ?_⟩
  intro x y hx hy
  simp only [hx, dite_true]
  exact h x y hx hy

theorem reach (h : Entries f n row col) (lo : ∀ r, Fits f n r → finrank F V ≤ r) :
    LinearMap.range (combine F col n) = ⊤ :=
  Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (lo _ (spanFit h)))

theorem separate (h : Entries f n row col) (lo : ∀ r, Fits f n r → finrank F V ≤ r) :
    Function.Injective (observe row n) := by
  have l := lo _ (observeFit h)
  have e := (observe row n).finrank_range_add_finrank_ker
  have z : finrank F (LinearMap.ker (observe row n)) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp z)

end BeilinsonSoule.Hankel
