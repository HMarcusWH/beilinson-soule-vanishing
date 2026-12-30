module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Tactic.Abel

/-!
Coincidence equations for general (possibly non-separated) supports.
D₀ is the incidence map with formal labels. p and j identify triple
and equation labels respectively. Enlargements can add generators
through adjoining more formal supports. We impose no injectivity on
either of the identification maps.
-/

@[expose] public section

namespace BeilinsonSoule.Gluing

variable {X Y U V : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup U] [AddCommGroup V]

structure Diagram (X Y U V : Type*) [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup U] [AddCommGroup V] where
  D₀ : X →+ Y
  p : X →+ U
  j : Y →+ V
  D : U →+ V
  comm : ∀ x, j (D₀ x) = D (p x)

namespace Diagram

variable (d : Diagram X Y U V)

def Cycle (x : X) := d.D (d.p x) = 0

def Filled (b : U) := ∃ y, d.D₀ y = 0 ∧ d.p y = b

def Cancel (a : Y) := ∃ k, d.p k = 0 ∧ d.D₀ k = a

theorem cycle_iff (x : X) : d.Cycle x ↔ d.j (d.D₀ x) = 0 := by
  rw [d.comm]; rfl

theorem filled_iff (x : X) : d.Filled (d.p x) ↔ d.Cancel (d.D₀ x) := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨x - y, by rw [map_sub, he, sub_self], by rw [map_sub, hy, sub_zero]⟩
  · rintro ⟨k, hk, he⟩
    exact ⟨x - k, by rw [map_sub, he, sub_self], by rw [map_sub, hk, sub_zero]⟩

/-- Two lifts give the same obstruction precisely modulo formal fillings.
No choice of a splitting is needed. -/
theorem same_residue (x y : X) :
    d.Filled (d.p x - d.p y) ↔ d.Cancel (d.D₀ x - d.D₀ y) := by
  simpa only [map_sub] using d.filled_iff (x - y)

/-- Every realizable vanishing equation in the quotient comes from
an actual cycle, including equations involving extra exterior rows. -/
theorem realize (a : Y) (ha : ∃ x, d.D₀ x = a) (hj : d.j a = 0) :
    ∃ x, d.Cycle x ∧ d.D₀ x = a := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨x, (d.cycle_iff x).mpr (by rw [hx, hj]), hx⟩

theorem all_iff :
    (∀ x, d.Cycle x → d.Filled (d.p x)) ↔
      (∀ a, (∃ x, d.D₀ x = a) → d.j a = 0 → d.Cancel a) := by
  constructor
  · intro h a ha hj
    obtain ⟨x, hx, rfl⟩ := d.realize a ha hj
    exact (d.filled_iff x).mp (h x hx)
  · intro h x hx
    exact (d.filled_iff x).mpr
      (h _ ⟨x, rfl⟩ ((d.cycle_iff x).mp hx))

/-- A dual test must vanish on the images of *all* allowed changes. -/
theorem separate {A : Type*} [AddCommGroup A] (l : Y →+ A)
    (ann : ∀ k, d.p k = 0 → l (d.D₀ k) = 0)
    (x : X) (nonzero : l (d.D₀ x) ≠ 0) : ¬d.Filled (d.p x) := by
  intro h
  obtain ⟨k, hk, he⟩ := (d.filled_iff x).mp h
  exact nonzero (he ▸ ann k hk : l (d.D₀ x) = 0)

/-- If an explicit list of changes has the required incidence vector,
then subtracting the changes recovers a formal filling of the same target. -/
theorem correct (x k : X) (hk : d.p k = 0) (he : d.D₀ k = d.D₀ x) :
    d.D₀ (x-k) = 0 ∧ d.p (x-k) = d.p x := by
  constructor
  · rw [map_sub, he, sub_self]
  · rw [map_sub, hk, sub_zero]

end Diagram

end BeilinsonSoule.Gluing

#print axioms BeilinsonSoule.Gluing.Diagram.all_iff
#print axioms BeilinsonSoule.Gluing.Diagram.same_residue
#print axioms BeilinsonSoule.Gluing.Diagram.separate
