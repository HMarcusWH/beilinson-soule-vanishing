module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-! First-order symplectic interpolation. All identities also hold in
characteristic two, with the same signs. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.Marks

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
  (ω : V →ₗ[k] V →ₗ[k] k)

def label (u : V × V) : V × k := (u.1, ω u.1 u.2)
def first (u v : V × V) : k := ω u.1 v.2 + ω u.2 v.1
def act (T A : V →ₗ[k] V) (u : V × V) : V × V :=
  (T u.1, T u.2 + A u.1)

theorem skew (halt : ∀ u, ω u u = 0) (u v : V) :
    ω v u = -ω u v := by
  have a := halt (u+v)
  simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at a
  exact eq_neg_of_add_eq_zero_left a

theorem same (halt : ∀ u, ω u u = 0) (u v : V × V) :
    label ω u = label ω v ↔ u.1 = v.1 ∧ first ω u v = 0 := by
  rcases u with ⟨x,a⟩
  rcases v with ⟨y,b⟩
  simp only [label, first, Prod.mk.injEq]
  by_cases e : x = y
  · subst y
    rw [skew ω halt x a, ← sub_eq_add_neg, sub_eq_zero]
    exact and_congr_right (fun _ => eq_comm)
  · simp only [e, false_and]

variable {T A : V →ₗ[k] V}

theorem first_invariant (iso : ∀ v w, ω (T v) (T w) = ω v w)
    (diff : ∀ v w, ω (T v) (A w) + ω (A v) (T w) = 0)
    (u v : V × V) : first ω (act T A u) (act T A v) = first ω u v := by
  simp only [first, act, map_add, LinearMap.add_apply, iso]
  rw [← add_assoc, add_right_comm _ _ (ω u.2 v.1), add_assoc, diff, add_zero]

theorem label_transport (iso : ∀ v w, ω (T v) (T w) = ω v w)
    (A : V →ₗ[k] V) (u : V × V) :
    label ω (act T A u) = (T u.1, (label ω u).2 + ω (T u.1) (A u.1)) := by
  simp only [act, label, map_add, iso]

theorem label_equiv (iso : ∀ v w, ω (T v) (T w) = ω v w)
    (inj : Function.Injective T) (A : V →ₗ[k] V) (u v : V × V) :
    label ω (act T A u) = label ω (act T A v) ↔ label ω u = label ω v := by
  rw [label_transport ω iso, label_transport ω iso]
  simp only [Prod.mk.injEq, inj.eq_iff]
  rcases u with ⟨x,a⟩
  rcases v with ⟨y,b⟩
  simp only [label, Prod.mk.injEq]
  by_cases e : x = y
  · subst y
    rw [add_left_inj]
  · simp only [e, false_and]

theorem realizes (v w : V) (h : ω v w = 1) (c : k) :
    label ω (v,c • w) = (v,c) := by
  simp [label, h]

theorem translate (v d w : V) (h : ω v w = 1) (c : k) :
    label ω (v,d - c • w) = (v, ω v d - c) := by
  simp [label, h]

def shear (e : V) (r : k) (v : V) := v + (r * ω e v) • e

theorem symplectic (halt : ∀ u, ω u u = 0) (e : V) (r : k) (v w : V) :
    ω (shear ω e r v) (shear ω e r w) = ω v w := by
  simp only [shear, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, halt, skew ω halt e v]
  ring

theorem derivative (halt : ∀ u, ω u u = 0) (e v d : V) (r : k) :
    label ω (v,d + (r * ω e v) • e) = (v,ω v d - r * (ω e v)^2) := by
  simp only [label,map_add,map_smul,smul_eq_mul,skew ω halt e v]
  congr 1
  ring

theorem arbitrary (halt : ∀ u, ω u u = 0) (e v d : V) (c : k)
    (h : ω e v ≠ 0) :
    ∃ r : k, label ω (v,d + (r * ω e v) • e) = (v,c) := by
  refine ⟨(ω v d-c)/(ω e v)^2,?_⟩
  rw [derivative ω halt,div_mul_cancel₀ _ (pow_ne_zero _ h),sub_sub_cancel]

end BeilinsonSoule.Marks
