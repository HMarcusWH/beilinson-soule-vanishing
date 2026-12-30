module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith

/-!
Integration on a graph with a height. Descending edges at a vertex
either agree or complete a descending square. Horizontal edges
complete a triangle with a lower vertex.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.DescentGraph

structure Data (V : Type) where
  o : V
  n : V → ℕ
  E : V → V → Prop
  sym : ∀ {x y}, E x y → E y x
  down : ∀ x, x ≠ o → ∃ y, E x y ∧ n y < n x
  diamond : ∀ {x y z}, E x y → n y < n x → E x z → n z < n x → y ≠ z →
    ∃ w, E y w ∧ n w < n y ∧ E z w ∧ n w < n z
  level : ∀ {x y}, E x y → n x = n y → ∃ z, E x z ∧ n z < n x ∧ E y z
  base : n o = 0
  least : ∀ x, n o ≤ n x

variable {V : Type} (D : Data V)

structure Closed (B : V → V → ℚ) : Prop where
  rev : ∀ {x y}, D.E x y → B x y + B y x = 0
  tri : ∀ {x y z}, D.E x y → D.n x = D.n y → D.E x z → D.n z < D.n x →
    D.E y z → B x y + B y z + B z x = 0
  sq : ∀ {x y z w}, D.E x y → D.n y < D.n x → D.E x z → D.n z < D.n x →
    y ≠ z → D.E y w → D.n w < D.n y → D.E z w → D.n w < D.n z →
    B x y + B y w + B w z + B z x = 0

def parent (x : V) : V := by
  classical
  exact if h : x ≠ D.o then (D.down x h).choose else x

theorem parent_spec {x : V} (h : x ≠ D.o) :
    D.E x (parent D x) ∧ D.n (parent D x) < D.n x := by
  rw [parent, dite_eq_left h]
  exact (D.down x h).choose_spec

variable (B : V → V → ℚ)

def walk : ℕ → V → ℚ
  | 0, _ => 0
  | i+1, x => walk i (parent D x) - B x (parent D x)

theorem walk_stable (z : B D.o D.o = 0) (i : ℕ) (x : V) (h : D.n x ≤ i) :
    walk D B (i+1) x = walk D B i x := by
  induction i generalizing x with
  | zero =>
    have H : x = D.o := by
      by_contra e
      exact (Nat.not_lt_zero _) (lt_of_lt_of_le (parent_spec D e).2 h)
    subst x
    simp [walk, parent, z]
  | succ i ih =>
    rw [walk, walk]
    congr 1
    apply ih
    by_cases e : x = D.o
    · subst x
      simp [parent, D.base]
    · exact Nat.le_of_lt_succ (lt_of_lt_of_le (parent_spec D e).2 h)

def pot (x : V) : ℚ := walk D B (D.n x) x

theorem walk_eq (z : B D.o D.o = 0) (x : V) (n : ℕ) (h : D.n x ≤ n) :
    walk D B n x = pot D B x := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (walk_stable D B z i x hi).trans ih

theorem parent_delta (z : B D.o D.o = 0) (x : V) (e : x ≠ D.o) :
    pot D B (parent D x) - pot D B x = B x (parent D x) := by
  have H := (parent_spec D e).2
  have h := walk_eq D B z x (D.n x + 1) (Nat.le_succ _)
  rw [walk, walk_eq D B z _ _ (le_of_lt H)] at h
  linarith

theorem downhill (z : B D.o D.o = 0) (C : Closed D B) (x y : V)
    (e : D.E x y) (l : D.n y < D.n x) : pot D B y - pot D B x = B x y := by
  suffices ∀ n : ℕ, ∀ a b, D.n a ≤ n → D.E a b → D.n b < D.n a →
      pot D B b - pot D B a = B a b by
    exact this (D.n x) x y le_rfl e l
  intro n
  induction n with
  | zero =>
    intro a b ha _ hb
    exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le hb ha))
  | succ n ih =>
    intro a b ha eab lb
    have ne : a ≠ D.o := by
      rintro rfl
      exact (not_lt_of_ge (D.least b)) lb
    obtain ⟨ep,lp⟩ := parent_spec D ne
    have hp := parent_delta D B z a ne
    by_cases eq : b = parent D a
    · rw [eq]
      exact hp
    obtain ⟨w,eb,hb,ec,hc⟩ := D.diamond eab lb ep lp eq
    have mb := ih b w (Nat.le_of_lt_succ (lt_of_lt_of_le lb ha)) eb hb
    have mc := ih (parent D a) w (Nat.le_of_lt_succ (lt_of_lt_of_le lp ha)) ec hc
    have sq := C.sq eab lb ep lp eq eb hb ec hc
    linarith [C.rev ep,C.rev ec]

theorem integrate (z : B D.o D.o = 0) (C : Closed D B) {x y : V} (h : D.E x y) :
    pot D B y - pot D B x = B x y := by
  rcases lt_trichotomy (D.n x) (D.n y) with l | l | l
  · linarith [downhill D B z C y x (D.sym h) l,C.rev h]
  · obtain ⟨u,hx,ll,hy⟩ := D.level h l
    have ly : D.n u < D.n y := l ▸ ll
    linarith [downhill D B z C x u hx ll,downhill D B z C y u hy ly,
      C.tri h l hx ll hy,C.rev hx]
  · exact downhill D B z C x y h l

theorem constant (P : V → ℚ) (h : ∀ x y, D.E x y → P x = P y) (x : V) :
    P x = P D.o := by
  suffices ∀ n, ∀ y, D.n y ≤ n → P y = P D.o from this (D.n x) x le_rfl
  intro n
  induction n with
  | zero =>
    intro y hy
    by_cases e : y = D.o
    · exact congrArg P e
    · exact False.elim (Nat.not_lt_zero _
        (lt_of_lt_of_le (parent_spec D e).2 hy))
  | succ n ih =>
    intro y hy
    by_cases e : y = D.o
    · exact congrArg P e
    obtain ⟨u,eu,lu⟩ := D.down y e
    exact (h y u eu).trans (ih u (Nat.le_of_lt_succ (lt_of_lt_of_le lu hy)))

end BeilinsonSoule.DescentGraph
