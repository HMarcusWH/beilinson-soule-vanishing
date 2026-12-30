module

public import Mathlib.Algebra.Group.Hom.Basic

/-! A single step of the augmented complex of dependencies.
There is no lower bound on the index beyond having the indicated
four consecutive maps. In the last step one uses a zero outgoing map.
-/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.RelationShift

variable {B₂ B₁ B₀ B F₂ F₁ F₀ : Type}
    [AddCommGroup B₂] [AddCommGroup B₁] [AddCommGroup B₀] [AddCommGroup B]
    [AddCommGroup F₂] [AddCommGroup F₁] [AddCommGroup F₀]

structure Step (B₂ B₁ B₀ B F₂ F₁ F₀ : Type)
    [AddCommGroup B₂] [AddCommGroup B₁] [AddCommGroup B₀] [AddCommGroup B]
    [AddCommGroup F₂] [AddCommGroup F₁] [AddCommGroup F₀] where
  p : B₂ →+ B₁
  q : B₁ →+ B₀
  r : B₀ →+ B
  high : F₂ →+ F₁
  low : F₁ →+ F₀
  g₂ : B₂ →+ F₂
  g₁ : B₁ →+ F₁
  g₀ : B₀ →+ F₀
  left : ∀ x, g₁ (p x) = high (g₂ x)
  right : ∀ x, g₀ (q x) = low (g₁ x)
  lift₂ : Function.Surjective g₂
  lift₁ : Function.Surjective g₁
  qp : ∀ x, q (p x) = 0
  rq : ∀ x, r (q x) = 0
  exact₁ : ∀ x, q x = 0 → ∃ y, p y = x
  exact₀ : ∀ x, r x = 0 → ∃ y, q y = x

variable (R : Step B₂ B₁ B₀ B F₂ F₁ F₀)

theorem forward (x : F₁) (h : R.low x = 0) :
    ∃ b, R.g₁ b = x ∧ R.g₀ (R.q b) = 0 ∧ R.r (R.q b) = 0 := by
  obtain ⟨b,rfl⟩ := R.lift₁ x
  exact ⟨b,rfl,by rw [R.right,h],R.rq b⟩

theorem backward (z : B₀) (h : R.g₀ z = 0) (e : R.r z = 0) :
    ∃ b, R.q b = z ∧ R.low (R.g₁ b) = 0 := by
  obtain ⟨b,rfl⟩ := R.exact₀ z e
  exact ⟨b,rfl,by rw [← R.right,h]⟩

theorem boundaries (b : B₁) :
    (∃ d, R.high d = R.g₁ b) ↔
    (∃ w, R.g₁ w = 0 ∧ R.q w = R.q b) := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨u,rfl⟩ := R.lift₂ d
    exact ⟨b-R.p u, by rw [map_sub,R.left,h,sub_self],by rw [map_sub,R.qp,sub_zero]⟩
  · rintro ⟨w,hw,h⟩
    obtain ⟨u,hu⟩ := R.exact₁ (b-w) (by rw [map_sub,h,sub_self])
    exact ⟨R.g₂ u,by rw [← R.left,hu,map_sub,hw,sub_zero]⟩

theorem classes (b c : B₁) :
    (∃ d, R.high d = R.g₁ b - R.g₁ c) ↔
    (∃ w, R.g₁ w = 0 ∧ R.q w = R.q b - R.q c) := by
  simpa only [map_sub] using boundaries R (b-c)

theorem exact_iff :
    (∀ x, R.low x = 0 → ∃ d, R.high d = x) ↔
    (∀ z, R.g₀ z = 0 → R.r z = 0 → ∃ w, R.g₁ w = 0 ∧ R.q w = z) := by
  constructor
  · intro h z hz ez
    obtain ⟨b,rfl,hb⟩ := backward R z hz ez
    exact (boundaries R b).mp (h _ hb)
  · intro h x hx
    obtain ⟨b,rfl,hb,eb⟩ := forward R x hx
    exact (boundaries R b).mpr (h _ hb eb)

end BeilinsonSoule.RelationShift
