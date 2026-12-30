module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Tactic.Abel

/-!
A presentation of the kernel of evaluation by literal dependencies.
Simplicial exactness of the coordinate spaces and generation at the
first two levels are explicit inputs to the diagram.
-/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.RelationTransfer

variable {B₁ B₀ B D₂ D₁ D₀ A T₂ T₁ T₀ T : Type}
    [AddCommGroup B₁] [AddCommGroup B₀] [AddCommGroup B]
    [AddCommGroup D₂] [AddCommGroup D₁] [AddCommGroup D₀] [AddCommGroup A]
    [AddCommGroup T₂] [AddCommGroup T₁] [AddCommGroup T₀] [AddCommGroup T]

structure Diagram (B₁ B₀ B D₂ D₁ D₀ A T₂ T₁ T₀ T : Type)
    [AddCommGroup B₁] [AddCommGroup B₀] [AddCommGroup B]
    [AddCommGroup D₂] [AddCommGroup D₁] [AddCommGroup D₀] [AddCommGroup A]
    [AddCommGroup T₂] [AddCommGroup T₁] [AddCommGroup T₀] [AddCommGroup T] where
  diffB : B₁ →+ B₀
  specB : B₀ →+ B
  highD : D₂ →+ D₁
  diffD : D₁ →+ D₀
  evalD : D₀ →+ A
  highT : T₂ →+ T₁
  diffT : T₁ →+ T₀
  specT : T₀ →+ T
  log₂ : D₂ →+ T₂
  log₁ : D₁ →+ T₁
  log₀ : D₀ →+ T₀
  log : A →+ T
  sum₁ : B₁ →+ D₁
  sum₀ : B₀ →+ D₀
  sum : B →+ A
  b0 : ∀ x, specB (diffB x) = 0
  d1 : ∀ x, diffD (highD x) = 0
  d0 : ∀ x, evalD (diffD x) = 0
  nat₂ : ∀ x, log₁ (highD x) = highT (log₂ x)
  nat₁ : ∀ x, log₀ (diffD x) = diffT (log₁ x)
  nat₀ : ∀ x, log (evalD x) = specT (log₀ x)
  sumDiff : ∀ x, sum₀ (diffB x) = diffD (sum₁ x)
  sumSpec : ∀ x, sum (specB x) = evalD (sum₀ x)
  sumZero : ∀ x, log₀ (sum₀ x) = 0
  liftB : Function.Surjective specB
  exactB : ∀ x, specB x = 0 → ∃ y, diffB y = x
  exactT₁ : ∀ x, diffT x = 0 → ∃ y, highT y = x
  exactT₀ : ∀ x, specT x = 0 → ∃ y, diffT y = x
  lift₂ : Function.Surjective log₂
  lift₁ : Function.Surjective log₁
  gen₁ : ∀ x, log₁ x = 0 → ∃ y, sum₁ y = x
  gen₀ : ∀ x, log₀ x = 0 → ∃ y, sum₀ y = x

variable (R : Diagram B₁ B₀ B D₂ D₁ D₀ A T₂ T₁ T₀ T)

theorem change_zero (x : D₀) (h : R.evalD x = 0) :
    ∃ b d, R.sum₀ b = x - R.diffD d ∧ R.sum (R.specB b) = 0 := by
  obtain ⟨t,ht⟩ := R.exactT₀ (R.log₀ x) (by rw [← R.nat₀,h,map_zero])
  obtain ⟨d,rfl⟩ := R.lift₁ t
  obtain ⟨b,hb⟩ := R.gen₀ (x - R.diffD d) (by rw [map_sub,R.nat₁,ht,sub_self])
  exact ⟨b,d,hb,by rw [R.sumSpec,hb,map_sub,h,R.d0,sub_self]⟩

theorem change_one (b : B₀) (d : D₁) (h : R.diffD d = R.sum₀ b) :
    ∃ y, R.sum₀ (R.diffB y) = R.sum₀ b := by
  obtain ⟨t,ht⟩ := R.exactT₁ (R.log₁ d) (by rw [← R.nat₁,h,R.sumZero])
  obtain ⟨w,rfl⟩ := R.lift₂ t
  obtain ⟨y,hy⟩ := R.gen₁ (d - R.highD w) (by rw [map_sub,R.nat₂,ht,sub_self])
  exact ⟨y,by rw [R.sumDiff,hy,map_sub,R.d1,sub_zero,h]⟩

theorem lift_dependency (b : B₀) :
    (∃ d, R.diffD d = R.sum₀ b) ↔
    (∃ c, R.sum₀ c = 0 ∧ R.specB c = R.specB b) := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨y,hy⟩ := change_one R b d h
    exact ⟨b - R.diffB y, by rw [map_sub,hy,sub_self], by rw [map_sub,R.b0,sub_zero]⟩
  · rintro ⟨c,hc,h⟩
    obtain ⟨y,hy⟩ := R.exactB (b-c) (by rw [map_sub,h,sub_self])
    exact ⟨R.sum₁ y,by rw [← R.sumDiff,hy,map_sub,hc,sub_zero]⟩

theorem equivalent_representatives (a b : B₀) :
    (∃ d, R.diffD d = R.sum₀ a - R.sum₀ b) ↔
    (∃ c, R.sum₀ c = 0 ∧ R.specB c = R.specB a - R.specB b) := by
  simpa only [map_sub] using lift_dependency R (a-b)

theorem lifting_iff_vanishing :
    (∀ x, R.evalD x = 0 → ∃ d, R.diffD d = x) ↔
    (∀ y, R.sum y = 0 → ∃ c, R.sum₀ c = 0 ∧ R.specB c = y) := by
  constructor
  · intro h y hy
    obtain ⟨b,rfl⟩ := R.liftB y
    exact (lift_dependency R b).mp (h _ (by rw [← R.sumSpec,hy]))
  · intro h x hx
    obtain ⟨b,d,hb,he⟩ := change_zero R x hx
    obtain ⟨e,he'⟩ := (lift_dependency R b).mpr (h _ he)
    exact ⟨e+d,by rw [map_add,he',hb,sub_add_cancel]⟩

theorem obstruction (y : B) (hy : R.sum y = 0)
    (h : ¬∃ c, R.sum₀ c = 0 ∧ R.specB c = y) :
    ∃ x, R.evalD x = 0 ∧ ¬∃ d, R.diffD d = x := by
  obtain ⟨b,rfl⟩ := R.liftB y
  exact ⟨R.sum₀ b, by rw [← R.sumSpec,hy], fun e => h ((lift_dependency R b).mp e)⟩

end BeilinsonSoule.RelationTransfer
