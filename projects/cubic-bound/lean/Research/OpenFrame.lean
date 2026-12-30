module

public import Research.CoverOrders
public import Mathlib.Order.Filter.Basic

/-!
Run the unit calculation at the generic point and then use the same
moves where all denominators specialize. This requires an evaluation
map on units with the indicated eventual properties. No specialization
map on the quotient of symbols is assumed.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.OpenFrame

open Filter
open BeilinsonSoule.FrameRoute BeilinsonSoule.OrderWitness BeilinsonSoule.CubicBound
open BeilinsonSoule.PoleUnits BeilinsonSoule.CoverOrders BeilinsonSoule.CubicPaths

variable {k L I V : Type} [Field k] [Field L] [Zero V]

def values (e : kˣ → I → Lˣ) : Q kˣ → I → Q Lˣ
  | (a,b,c,d), i => (e a i, e b i, e c i, e d i)

structure Specializes (f : Filter I) (e : kˣ → I → Lˣ) : Prop where
  one : ∀ᶠ i in f, e 1 i = 1
  minus : ∀ᶠ i in f, e (-1) i = -1
  mul : ∀ a b, ∀ᶠ i in f, e (a*b) i = e a i * e b i
  inv : ∀ a, ∀ᶠ i in f, e a⁻¹ i = (e a i)⁻¹
  defined : ∀ p : Q kˣ, dn p ≠ 0 → nm p ≠ 0 →
    ∀ᶠ i in f, dn (values e p i) ≠ 0 ∧ nm (values e p i) ≠ 0

def flag (f : Filter I) (e : kˣ → I → Lˣ) (F : Q Lˣ → V) (p : Q kˣ) : ℕ := by
  classical
  exact if ∀ᶠ i in f, F (values e p i) = 0 then 0 else 1

variable (f : Filter I) (e : kˣ → I → Lˣ) (F : Q Lˣ → V)

theorem flag_zero (p : Q kˣ) :
    flag f e F p = 0 ↔ ∀ᶠ i in f, F (values e p i) = 0 := by
  classical
  simp [flag]

theorem moves (ev : Specializes f e) (j : Op) (p : Q kˣ) :
    ∀ᶠ i in f, values e (run1 j p) i = run1 j (values e p i) := by
  obtain ⟨a,b,c,d⟩ := p
  filter_upwards [ev.inv a,ev.inv d,ev.mul a b,ev.mul c d] with i ha hd hab hcd
  cases j <;> simp only [values,run1,ha,hd,hab,hcd]

theorem lift (ev : Specializes f e) (h : Law F) : Law (flag f e F) where
  swap j p hj hp := by
    rw [flag_zero] at hp ⊢
    filter_upwards [hp,moves f e ev j p] with i hx hy
    exact h.swap _ _ hj (hy ▸ hx)
  frame p d n hp := by
    rw [flag_zero] at hp ⊢
    filter_upwards [hp,moves f e ev Op.f p,ev.defined p d n] with i hx hy hz
    exact h.frame _ hz.1 hz.2 (hy ▸ hx)
  single a b c d ha := by
    rw [flag_zero]
    filter_upwards [ev.one,ev.minus] with i h1 h2
    exact h.single (e a i) (e b i) (e c i) (e d i) (by
      rcases ha with rfl|rfl
      · exact Or.inl h1
      · exact Or.inr h2)
  cancel a b c d ha := by
    rw [flag_zero]
    filter_upwards [ev.one,ev.mul a b] with i h1 h2
    exact h.cancel (e a i) (e b i) (e c i) (e d i) (by rw [← h2,ha,h1])

theorem four_open (ev : Specializes f e) (h : Law F)
    (s t l z w : kˣ) (v₁ v₂ v₃ : Order k)
    (hl : (l:k) = (s:k)-1) (hz : (z:k) = (s:k)*(1-(t:k)^3)) (hw : (w:k) = (z:k)-1)
    (h₁ : v₁.v s = 1 ∧ v₁.v t = -2)
    (h₂ : v₂.v s = 1 ∧ v₂.v t = 1)
    (h₃ : v₃.v s = -1 ∧ v₃.v t = -1) :
    ∀ᶠ i in f, F (values e (ab4Q s t l z w) i) = 0 ∧
      F (values e (ac4Q s t l z w) i) = 0 ∧ F (values e (bc4Q s t l z w) i) = 0 := by
  have H := lift f e F ev h
  have w0 := order4 v₁ s t l z w hl hz hw _ _ h₁.1 h₁.2 (by decide) (by decide) (by decide)
  have w1 := order4 v₂ s t l z w hl hz hw _ _ h₂.1 h₂.2 (by decide) (by decide) (by decide)
  have w2 := order4 v₃ s t l z w hl hz hw _ _ h₃.1 h₃.2 (by decide) (by decide) (by decide)
  obtain ⟨h0s,h0t,h0l,h0z,h0w⟩ := w0
  have z0 := ab4_zero _ H v₁ _ (ab4_cost _ s t l z w h0s h0t h0l h0z h0w)
    (ab4_product s t l z w)
  obtain ⟨h1s,h1t,h1l,h1z,h1w⟩ := w1
  have z1 := ac4_zero _ H v₂ _ (ac4_cost _ s t l z w h1s h1t h1l h1z h1w)
    (ac4_product s t l z w)
  obtain ⟨h2s,h2t,h2l,h2z,h2w⟩ := w2
  have z2 := bc4_zero _ H v₃ _ (bc4_cost _ s t l z w h2s h2t h2l h2z h2w)
    (bc4_product s t l z w)
  rw [flag_zero] at z0 z1 z2
  exact z0.and (z1.and z2)

theorem mixed_open (ev : Specializes f e) (h : Law F)
    (s t l w : kˣ) (v₁ v₂ v₃ : Order k)
    (hl : (l:k) = (s:k)^2-1) (hw : (w:k) = (s:k)^2-(t:k)^6)
    (h₁ : v₁.v s = -1 ∧ v₁.v t = 1)
    (h₂ : v₂.v s = 1 ∧ v₂.v t = 2)
    (h₃ : v₃.v s = -2 ∧ v₃.v t = -1) :
    ∀ᶠ i in f, F (values e (ab23Q s t l w) i) = 0 ∧
      F (values e (ac23Q s t l w) i) = 0 ∧ F (values e (bc23Q s t l w) i) = 0 := by
  have H := lift f e F ev h
  have w0 := order23 v₁ s t l w hl hw _ _ h₁.1 h₁.2 (by decide) (by decide)
  have w1 := order23 v₂ s t l w hl hw _ _ h₂.1 h₂.2 (by decide) (by decide)
  have w2 := order23 v₃ s t l w hl hw _ _ h₃.1 h₃.2 (by decide) (by decide)
  obtain ⟨h0s,h0t,h0l,h0w⟩ := w0
  have z0 := ab23_zero _ H v₁ _ (ab23_cost _ s t l w h0s h0t h0l h0w)
    (ab23_product s t l w)
  obtain ⟨h1s,h1t,h1l,h1w⟩ := w1
  have z1 := ac23_zero _ H v₂ _ (ac23_cost _ s t l w h1s h1t h1l h1w)
    (ac23_product s t l w)
  obtain ⟨h2s,h2t,h2l,h2w⟩ := w2
  have z2 := bc23_zero _ H v₃ _ (bc23_cost _ s t l w h2s h2t h2l h2w)
    (bc23_product s t l w)
  rw [flag_zero] at z0 z1 z2
  exact z0.and (z1.and z2)

end BeilinsonSoule.OpenFrame
