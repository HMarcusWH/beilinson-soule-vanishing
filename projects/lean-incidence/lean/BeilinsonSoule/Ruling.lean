module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Tactic.Abel

/-!
The diagram chase of DEL-PEZZO.md. The vertical maps dD and dF include
the signs. Boundary identities, coning and horizontal exactness are
explicit inputs. The finite graph exactness is treated separately.
-/

@[expose] public section

namespace BeilinsonSoule.Ruling

variable {L₃ L₄ D₃ D₄ D₅ F₂ F₃ A₂ P : Type*}
  [AddCommGroup L₃] [AddCommGroup L₄] [AddCommGroup D₃]
  [AddCommGroup D₄] [AddCommGroup D₅] [AddCommGroup F₂]
  [AddCommGroup F₃] [AddCommGroup A₂] [AddCommGroup P]

structure Grid (L₃ L₄ D₃ D₄ D₅ F₂ F₃ A₂ P : Type*)
    [AddCommGroup L₃] [AddCommGroup L₄] [AddCommGroup D₃]
    [AddCommGroup D₄] [AddCommGroup D₅] [AddCommGroup F₂]
    [AddCommGroup F₃] [AddCommGroup A₂] [AddCommGroup P] where
  dL : L₄ →+ L₃
  dD : D₄ →+ D₃
  dD' : D₅ →+ D₄
  dF : F₃ →+ F₂
  j : P →+ L₃
  b : L₃ →+ D₃
  b' : L₄ →+ D₄
  c : D₄ →+ F₂
  c' : D₅ →+ F₃
  g : F₃ →+ A₂
  square : ∀ t, dD (dD' t) = 0
  left : ∀ a, b (dL a) = dD (b' a)
  right : ∀ t, c (dD' t) = dF (c' t)
  exactL : ∀ a, b a = 0 ↔ ∃ z, j z = a
  exactD : ∀ v, c v = 0 ↔ ∃ a, b' a = v
  exactF : ∀ x, g x = 0 ↔ ∃ t, c' t = x
  cone : ∀ v, dD v = 0 → ∃ t, dD' t = v

namespace Grid

variable (R : Grid L₃ L₄ D₃ D₄ D₅ F₂ F₃ A₂ P)

def Solves (y : F₂) := ∃ x, R.dF x = y ∧ R.g x = 0

def Simultaneous (w : L₃) := ∃ a z, R.j z = w - R.dL a

theorem two_equations (w : L₃) (v : D₄) (hv : R.dD v = R.b w) :
    R.Solves (R.c v) ↔ R.Simultaneous w := by
  constructor
  · rintro ⟨x, hx, hg⟩
    obtain ⟨t, rfl⟩ := (R.exactF _).mp hg
    have hc : R.c (v - R.dD' t) = 0 := by
      rw [map_sub, R.right, hx, sub_self]
    obtain ⟨a, ha⟩ := (R.exactD _).mp hc
    have hz : R.b (w - R.dL a) = 0 := by
      rw [map_sub, R.left, ha, map_sub, hv, R.square, sub_zero, sub_self]
    exact ⟨a, (R.exactL _).mp hz⟩
  · rintro ⟨a, z, hz⟩
    have h := (R.exactL _).mpr ⟨z, hz⟩
    rw [map_sub, R.left] at h
    obtain ⟨t, ht⟩ := R.cone (v - R.b' a) (by rwa [map_sub, hv])
    refine ⟨R.c' t, ?_, (R.exactF _).mpr ⟨t, rfl⟩⟩
    have hh := (R.exactD (R.b' a)).mpr ⟨a, rfl⟩
    rw [← R.right, ht, map_sub, hh, sub_zero]

theorem choose_primitive (w : L₃) (v v' : D₄)
    (h : R.dD v = R.b w) (h' : R.dD v' = R.b w) :
    R.Solves (R.c v) ↔ R.Solves (R.c v') :=
  (R.two_equations w v h).trans (R.two_equations w v' h').symm

theorem residue (x : F₃) :
    R.Solves (R.dF x) ↔ ∃ t, R.dF t = 0 ∧ R.g t = R.g x := by
  constructor
  · rintro ⟨s, hs, hsg⟩
    exact ⟨x - s, by rw [map_sub, hs, sub_self], by rw [map_sub, hsg, sub_zero]⟩
  · rintro ⟨t, ht, htg⟩
    exact ⟨x - t, by rw [map_sub, ht, sub_zero], by rw [map_sub, htg, sub_self]⟩

/-- All closed changes of the first primitive are allowed. -/
theorem lift {S : Type*} [AddCommGroup S] (θ : P →+ S) (d : L₃ →+ S)
    (pentad : ∀ z, d (R.j z) = θ z) (sq : ∀ a, d (R.dL a) = 0)
    (w : L₃) :
    (∃ z, θ z = d w) ↔
      ∃ (k : L₃) (v : D₄), d k = 0 ∧ R.dD v = R.b (w - k) ∧ R.Solves (R.c v) := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨w - R.j z, 0, by rw [map_sub, pentad, hz, sub_self], ?_, ?_⟩
    · rw [sub_sub_cancel, map_zero]
      exact ((R.exactL _).mpr ⟨z, rfl⟩).symm
    · exact ⟨0, by rw [map_zero, map_zero], map_zero R.g⟩
  · rintro ⟨k, v, hk, hv, hy⟩
    obtain ⟨a, z, hz⟩ := (R.two_equations _ _ hv).mp hy
    refine ⟨z, ?_⟩
    rw [← pentad, hz, map_sub, map_sub, hk, sq, sub_zero, sub_zero]

end Grid

end BeilinsonSoule.Ruling

#print axioms BeilinsonSoule.Ruling.Grid.two_equations
#print axioms BeilinsonSoule.Ruling.Grid.choose_primitive
#print axioms BeilinsonSoule.Ruling.Grid.residue
#print axioms BeilinsonSoule.Ruling.Grid.lift
