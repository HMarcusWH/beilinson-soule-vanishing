module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module

/-!
A finite coning and transport argument for a bounded presentation.
V is the inversion-odd space of labels.  U is the ordinary free pre-symbol
space.  P consists of ordinary five terms.  The semilocal Bloch comparison
enters through the hypothesis `comparison` in the last two theorems.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.SymbolReduction

variable {U V W H : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup H] [Module ℚ U] [Module ℚ V] [Module ℚ W] [Module ℚ H]

def five (a b c d e : V) := a-b+c-d+e

omit [Module ℚ V] in
theorem flip (a b c d e : V) : five a b c d e = five e d c b a := by
  dsimp [five]
  abel

omit [Module ℚ V] in
theorem cone (a b c d e ab ac ad ae bc bd be cd ce de : V) :
    five a b c d e = five (five ab ac ad ae a) (five ab bc bd be b)
      (five ac bc cd ce c) (five ad bd cd de d) (five ae be ce de e) := by
  dsimp [five]
  abel

theorem coned (B : Submodule ℚ V) (a b c d e ab ac ad ae bc bd be cd ce de : V)
    (ha : five ab ac ad ae a ∈ B) (hb : five ab bc bd be b ∈ B)
    (hc : five ac bc cd ce c ∈ B) (hd : five ad bd cd de d ∈ B)
    (he : five ae be ce de e ∈ B) : five a b c d e ∈ B := by
  rw [cone a b c d e ab ac ad ae bc bd be cd ce de]
  exact B.add_mem (B.sub_mem (B.add_mem (B.sub_mem ha hb) hc) hd) he

theorem transport (B S : Submodule ℚ V) (x y : V)
    (h : x-y ∈ B) (hy : y ∈ S) : x ∈ S ⊔ B := by
  rw [Submodule.mem_sup]
  exact ⟨y,hy,x-y,h,by abel⟩

theorem decompose (B S : Submodule ℚ V) (x : V)
    (h : x ∈ S ⊔ B) : ∃ y ∈ S, x-y ∈ B := by
  rw [Submodule.mem_sup] at h
  obtain ⟨y,hy,z,hz,rfl⟩ := h
  exact ⟨y,hy,by simpa using hz⟩

theorem preserve (E : V →ₗ[ℚ] H) (B : Submodule ℚ V)
    (h : B ≤ LinearMap.ker E) (x y : V) (p : x-y ∈ B) : E x = E y := by
  simpa [LinearMap.mem_ker, sub_eq_zero] using h p

theorem distribute (i : V →ₗ[ℚ] U) (G : U →ₗ[ℚ] V) (a : V) (w u : U)
    (h : i a = (1/2 : ℚ) • (w-u)) (hi : G u = -G w) : G (i a) = G w := by
  rw [h,map_smul,map_sub,hi]
  module

theorem from_generators (P : Set U) (B : Submodule ℚ V) (F : U →ₗ[ℚ] V)
    (h : ∀ x ∈ P, F x ∈ B) : ∀ x ∈ Submodule.span ℚ P, F x ∈ B := by
  have he : Submodule.span ℚ P ≤ B.comap F := Submodule.span_le.mpr h
  exact fun _ hx => he hx

theorem generate (i : V →ₗ[ℚ] U) (G : U →ₗ[ℚ] V)
    (D : V →ₗ[ℚ] W) (B : Submodule ℚ V) (P : Set U) (L : Set V)
    (total : Submodule.span ℚ L = ⊤)
    (comparison : ∀ x, D x = 0 → i x ∈ Submodule.span ℚ P)
    (pentad : ∀ u ∈ P, G u ∈ B)
    (correction : ∀ l ∈ L, l + (1/2 : ℚ) • G (i l) ∈ B)
    (x : V) (dx : D x = 0) : x ∈ B := by
  let F : V →ₗ[ℚ] V := LinearMap.id + (1/2 : ℚ) • (G.comp i)
  have hc : x + (1/2 : ℚ) • G (i x) ∈ B := by
    exact from_generators L B F correction x (by rw [total]; trivial)
  have hp := from_generators P B G pentad (i x) (comparison x dx)
  simpa using B.sub_mem hc (B.smul_mem (1/2 : ℚ) hp)

theorem bounded (i : V →ₗ[ℚ] U) (G : U →ₗ[ℚ] V)
    (D : V →ₗ[ℚ] W) (E : V →ₗ[ℚ] H) (B S : Submodule ℚ V) (P : Set U) (L : Set V)
    (total : Submodule.span ℚ L = ⊤)
    (comparison : ∀ x, D x = 0 → i x ∈ Submodule.span ℚ P)
    (pentad : ∀ u ∈ P, G u ∈ S ⊔ B)
    (correction : ∀ l ∈ L, l + (1/2 : ℚ) • G (i l) ∈ S ⊔ B)
    (Db : B ≤ LinearMap.ker D) (Eb : B ≤ LinearMap.ker E)
    (x : V) (dx : D x = 0) :
    ∃ y ∈ S, D y = 0 ∧ E y = E x ∧ x-y ∈ B := by
  have hx := generate i G D (S ⊔ B) P L total comparison pentad correction x dx
  obtain ⟨y,hy,hxy⟩ := decompose B S x hx
  exact ⟨y,hy,(preserve D B Db x y hxy).symm.trans dx,(preserve E B Eb x y hxy).symm,hxy⟩

end BeilinsonSoule.SymbolReduction
