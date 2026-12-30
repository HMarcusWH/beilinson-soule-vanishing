module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel

/-!
The connecting map in degrees r and r-1. All point spaces already
mean direct sums over the marked points. Only the displayed chain
identities and two assertions about vertex maps are used.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.Frames

structure Window where
  top : Type
  mid : Type
  low : Type
  [addTop : AddCommGroup top]
  [addMid : AddCommGroup mid]
  [addLow : AddCommGroup low]
  d : top →+ mid
  e : mid →+ low
  square : ∀ x, e (d x) = 0

attribute [instance] Window.addTop Window.addMid Window.addLow

structure Arrow (P Q : Window) where
  top : P.top →+ Q.top
  mid : P.mid →+ Q.mid
  low : P.low →+ Q.low
  d : ∀ x, Q.d (top x) = mid (P.d x)
  e : ∀ x, Q.e (mid x) = low (P.e x)

variable {P Q : Window}

/-- Surjectivity on homology in the middle degree. -/
def Onto (i : Arrow P Q) : Prop :=
  ∀ c, Q.e c = 0 → ∃ z u, P.e z = 0 ∧ c = i.mid z + Q.d u

/-- Injectivity on homology in the middle degree. -/
def Faithful (i : Arrow P Q) : Prop :=
  ∀ z, P.e z = 0 → (∃ u, Q.d u = i.mid z) → ∃ v, P.d v = z

/-- Singly marked chains V and smaller marked group chains K,
ordinary frame chains B and smaller group chains G. M denotes
the stabilized marked group. -/
structure Square (K G V B M : Window) where
  i : Arrow G B
  j : Arrow K V
  change : Arrow V B
  delta : Arrow K G
  aug : Arrow V M
  stab : Arrow K M
  comm : ∀ z, change.mid (j.mid z) = i.mid (delta.mid z)
  aug_j : ∀ z, aug.mid (j.mid z) = stab.mid z
  lift : Onto j
  reflect : Faithful i

variable {K G V B M : Window} (s : Square K G V B M)

/-- A marking supported on finitely many fibres. Each component
stabilizes to a boundary. Only their total difference must bound. -/
def Input (z : K.mid) (v : G.top) : Prop :=
  K.e z = 0 ∧ (∃ w, M.d w = s.stab.mid z) ∧ G.d v = s.delta.mid z

theorem correct (L : V.mid) (b : B.top)
    (closed : V.e L = 0) (vanish : s.aug.mid L = 0)
    (hb : B.d b = s.change.mid L) :
    ∃ (z : K.mid) (v : G.top) (u : V.top),
      Input s z v ∧ M.d (s.aug.top u) = -s.stab.mid z ∧
        B.d (b - s.change.top u - s.i.top v) = 0 := by
  obtain ⟨z,u,hz,rfl⟩ := s.lift L closed
  have neg : M.d (s.aug.top u) = -s.stab.mid z := by
    rw [s.aug.d]
    rw [map_add, s.aug_j] at vanish
    calc
      _ = -s.stab.mid z + (s.stab.mid z + s.aug.mid (V.d u)) := by abel
      _ = _ := by rw [vanish,add_zero]
  have hc : B.d (b - s.change.top u) = s.i.mid (s.delta.mid z) := by
    rw [map_sub, hb, map_add, s.comm, s.change.d, add_sub_cancel_right]
  obtain ⟨v,hv⟩ := s.reflect (s.delta.mid z)
    (by rw [s.delta.e, hz, map_zero]) ⟨_,hc⟩
  exact ⟨z, v, u, ⟨hz, ⟨-s.aug.top u, by rw [map_neg,neg,neg_neg]⟩, hv⟩,
    neg, by rw [map_sub, hc, s.i.d, hv, sub_self]⟩

variable {T : Type} [AddCommGroup T]

/-- Images in the target modulo boundaries. The prism identity here
is only used for the top-degree marked chains, and on smaller
chains for independence of the representative. -/
structure Projection (s : Square K G V B M) (T : Type) [AddCommGroup T] where
  frame : B.top →+ T
  group : G.top →+ T
  prism : M.mid →+ T
  frame_zero : ∀ b, B.d b = 0 → frame b = 0
  vertex : ∀ v, frame (s.i.top v) = group v
  homotopy : ∀ u, frame (s.change.top u) = prism (M.d (s.aug.top u))
  smaller : ∀ w, group (s.delta.top w) = prism (s.stab.mid (K.d w))

variable (f : Projection s T)

def value (z : K.mid) (v : G.top) : T := f.group v - f.prism (s.stab.mid z)

theorem vertex_zero (v : G.top) (h : G.d v = 0) : f.group v = 0 := by
  rw [← f.vertex]
  exact f.frame_zero _ (by rw [s.i.d, h, map_zero])

theorem independent {z z' : K.mid} {v v' : G.top}
    (h : Input s z v) (h' : Input s z' v') (w : K.top)
    (hw : z - z' = K.d w) :
    value s f z v = value s f z' v' := by
  have t := vertex_zero s f (v-v'-s.delta.top w) (by
    rw [map_sub,map_sub,h.2.2,h'.2.2,← map_sub, hw,s.delta.d,sub_self])
  rw [map_sub,map_sub,f.smaller,← hw,map_sub,map_sub] at t
  unfold value
  apply sub_eq_zero.mp
  rw [← t]
  abel

theorem represent (L : V.mid) (b : B.top)
    (closed : V.e L = 0) (vanish : s.aug.mid L = 0)
    (hb : B.d b = s.change.mid L) :
    ∃ z v, Input s z v ∧ value s f z v = f.frame b := by
  obtain ⟨z,v,u,h,hneg,hb'⟩ := correct s L b closed vanish hb
  have e := f.frame_zero _ hb'
  rw [map_sub, map_sub, f.homotopy, hneg, map_neg, f.vertex] at e
  refine ⟨z,v,h,?_⟩
  unfold value
  rw [sub_neg_eq_add,sub_eq_zero] at e
  rw [← e, add_sub_cancel_right]

theorem surjective
    (cone : ∀ x : T, ∃ (L : V.mid) (b : B.top),
       V.e L = 0 ∧ s.aug.mid L = 0 ∧ B.d b = s.change.mid L ∧ f.frame b = x)
    (x : T) : ∃ z v, Input s z v ∧ value s f z v = x := by
  obtain ⟨L,b,hL,ha,hb,rfl⟩ := cone x
  exact represent s f L b hL ha hb

end BeilinsonSoule.Frames
