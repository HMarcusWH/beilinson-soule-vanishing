module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel

/-!
Independent translations and three commuting group actions.
In the intended application A is already the quotient by the split span.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.ThreeChanges

variable {A G H J : Type} [AddCommGroup A] [Group G] [Group H] [Group J]
    [DistribMulAction G A] [DistribMulAction H A] [DistribMulAction J A]

def diff (g : G) (x : A) := g • x - x

theorem unit (x : A) : diff (1 : G) x = 0 := by simp [diff]

theorem mul (a b : G) (x : A) : diff (a*b) x = a • diff b x + diff a x := by
  simp only [diff,mul_smul,smul_sub]
  abel

theorem fixed (g : G) (x : A) : diff g x = 0 ↔ g • x = x := sub_eq_zero

theorem conj (a b : G) (x : A) :
    diff (a*b*a⁻¹) x = a • diff b (a⁻¹ • x) := by
  simp [diff,mul_smul,smul_sub]

theorem equiv [SMulCommClass G H A] (g : G) (h : H) (x : A) :
    diff h (g • x) = g • diff h x := by rw [diff,diff,smul_sub,smul_comm g h]

theorem swap [SMulCommClass G H A] (g : G) (h : H) (x : A) :
    diff g (diff h x) = diff h (diff g x) := by
  simp only [diff,smul_sub,smul_comm g h]
  abel

def Generated (U : Set G) : Prop :=
  ∀ P : G → Prop, P 1 → (∀ a b, P a → P b → P (a*b)) →
    (∀ a b, b ∈ U → P (a*b*a⁻¹)) → ∀ g, P g

theorem extend (U : Set G) (gen : Generated U) (T : A → A)
    (comm : ∀ (g : G) x, T (g • x) = g • T x)
    (small : ∀ g ∈ U, ∀ x, diff g (T x) = 0) :
    ∀ g : G, ∀ x, diff g (T x) = 0 := by
  apply gen (fun g => ∀ x, diff g (T x) = 0)
  · intro x; exact unit _
  · intro a b ha hb x
    rw [mul,ha,hb,smul_zero,zero_add]
  · intro a b h x
    rw [conj,← comm,small b h,smul_zero]

variable [SMulCommClass G H A] [SMulCommClass G J A] [SMulCommClass H J A]

omit [SMulCommClass H J A] in
theorem first (U : Set G) (hg : Generated U) (h : H) (j : J)
    (e : ∀ g ∈ U, ∀ x : A, diff g (diff h (diff j x)) = 0) :
    ∀ (g : G) (x : A), diff g (diff h (diff j x)) = 0 := by
  apply extend U hg (fun x : A => diff h (diff j x)) _ e
  intro g x
  rw [equiv g j,equiv g h]

theorem mixed (U : Set G) (V : Set H) (W : Set J)
    (hg : Generated U) (hh : Generated V) (hj : Generated W)
    (e : ∀ g ∈ U, ∀ h ∈ V, ∀ j ∈ W, ∀ x : A, diff g (diff h (diff j x)) = 0) :
    ∀ (g : G) (h : H) (j : J) (x : A), diff g (diff h (diff j x)) = 0 := by
  let _ : SMulCommClass H G A := ⟨fun h g x => (smul_comm g h x).symm⟩
  let _ : SMulCommClass J G A := ⟨fun j g x => (smul_comm g j x).symm⟩
  let _ : SMulCommClass J H A := ⟨fun j h x => (smul_comm h j x).symm⟩
  have a : ∀ h ∈ V, ∀ j ∈ W, ∀ (g : G) (x : A),
      diff g (diff h (diff j x)) = 0 := by
    intro h hm j jm
    exact first U hg h j (fun g gm => e g gm h hm j jm)
  have b : ∀ (g : G), ∀ j ∈ W, ∀ (h : H) (x : A),
      diff h (diff g (diff j x)) = 0 := by
    intro g j jm
    apply first V hh g j
    intro h hm x
    rw [← swap g h, a h hm j jm]
  intro g h j x
  rw [swap g h,swap g j,swap h j]
  refine first W hj h g ?_ j x
  intro i hi y
  rw [← swap h i,← swap g i,b g i hi]

omit [SMulCommClass G H A] in
theorem filtered (g : G) (h : H) (x : A)
    (e : ∀ (j : J) (y : A), diff g (diff h (diff j y)) = 0) (j : J) :
    j • diff g (diff h x) = diff g (diff h x) := by
  rw [← fixed,← swap g j,← swap h j,e]

end BeilinsonSoule.ThreeChanges
