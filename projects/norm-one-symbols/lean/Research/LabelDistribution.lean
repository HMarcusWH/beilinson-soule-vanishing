module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum

/-!
A finite coefficient test. A pushforward on the free rational space has no
eigenvalue greater than one. The last theorem handles simultaneous relations
once injectivity modulo the second operation is known.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.LabelDistribution

open Finsupp

variable {X : Type}

theorem powers (f : X → X) (x : X →₀ ℚ) (c : ℚ)
    (h : mapDomain f x = c • x) (n : ℕ) :
    mapDomain (f^[n]) x = (c^n) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ',mapDomain_comp,ih,mapDomain_smul,h,smul_smul,pow_succ]

theorem rigid (f : X → X) (x : X →₀ ℚ) (c : ℚ) (hc : 1 < c)
    (h : mapDomain f x = c • x) : x = 0 := by
  classical
  ext i
  let s : ℕ → (↥x.support → Bool) := fun n j => decide (f^[n] j.val = i)
  obtain ⟨n,m,ne,he⟩ := Finite.exists_ne_map_eq_of_infinite s
  have heq : mapDomain (f^[n]) x i = mapDomain (f^[m]) x i := by
    rw [mapDomain_apply,mapDomain_apply]
    apply Finset.sum_congr rfl
    intro j hj
    have hh := congrFun he ⟨j,hj⟩
    simp [s] at hh
    simp [single_apply,hh]
  rw [powers _ _ _ h n,powers _ _ _ h m] at heq
  simp only [smul_apply,smul_eq_mul] at heq
  by_contra ht
  change x i ≠ 0 at ht
  exact ne ((pow_right_strictMono₀ hc).injective (mul_right_cancel₀ ht heq))

theorem square_test (f : X → X) (x : X →₀ ℚ)
    (h : x+x-(1/2 : ℚ) • mapDomain f x = 0) : x = 0 := by
  apply rigid f x 4 (by norm_num)
  calc
    _ = (4:ℚ) • x - (2:ℚ) • (x+x-(1/2 : ℚ) • mapDomain f x) := by module
    _ = _ := by rw [h,smul_zero,sub_zero]

theorem frobenius_test (f : X → X) (x : X →₀ ℚ) (p : ℚ) (hp : 1 < p)
    (h : mapDomain f x - (p^2) • x = 0) : x = 0 :=
  rigid f x (p^2) (one_lt_pow₀ hp (by decide)) (sub_eq_zero.mp h)

variable {U V W : Type} [AddCommGroup U] [Module ℚ U]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

theorem faithful (E : V →ₗ[ℚ] (X →₀ ℚ)) (R : U →ₗ[ℚ] V) (t : U →ₗ[ℚ] (X →₀ ℚ))
    (q : X → X) (descend : LinearMap.ker t ≤ LinearMap.ker R)
    (square : ∀ u, E (R u) = t u + t u - (1/2 : ℚ) • mapDomain q (t u))
    (u : U) (hu : E (R u) = 0) : R u = 0 := by
  rw [square] at hu
  exact descend (LinearMap.mem_ker.mpr (square_test q _ hu))

theorem mixed (B : U →ₗ[ℚ] W) (F : V →ₗ[ℚ] W) (E : W →ₗ[ℚ] (X →₀ ℚ))
    (P : U →ₗ[ℚ] U) (J : U →ₗ[ℚ] V)
    (commute : ∀ w, B (P w) = F (J w))
    (cancel : ∀ u, E (B u) ∈ LinearMap.range (E.comp F) → u ∈ LinearMap.range P)
    (inj : Function.Injective (E.comp F)) (u : U) (v : V)
    (h : E (B u + F v) = 0) : B u + F v = 0 := by
  have hu : E (B u) ∈ LinearMap.range (E.comp F) := by
    refine ⟨-v,?_⟩
    rw [LinearMap.comp_apply,map_neg,map_neg]
    rw [map_add,add_eq_zero_iff_eq_neg] at h
    exact h.symm
  obtain ⟨w,rfl⟩ := cancel u hu
  rw [commute,← map_add] at h ⊢
  have hz : J w + v = 0 := inj (by simpa using h)
  rw [hz,map_zero]

end BeilinsonSoule.LabelDistribution
