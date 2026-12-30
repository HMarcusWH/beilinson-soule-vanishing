module

public import BeilinsonSoule.PlaneProjection

/-!
The four comparison steps between a signed switch cycle and a bar cycle.
The two differentials commute. At the two ends these are quotient tests
modulo the indicated images, including arbitrary bar boundaries.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Plane

variable {X : ℕ → ℕ → Type*} [∀ i j, AddCommGroup (X i j)]

/-- Horizontal positions 0 to 5 are the coefficient, vertices, edges,
plane cycles, switches and pentads. The other index is the group degree. -/
structure Diagram (X : ℕ → ℕ → Type*) [∀ i j, AddCommGroup (X i j)] where
  h : ∀ i j, X (i+1) j →+ X i j
  v : ∀ i j, X i (j+1) →+ X i j
  hh : ∀ i j x, h i j (h (i+1) j x) = 0
  vv : ∀ i j x, v i j (v i (j+1) x) = 0
  sq : ∀ i j x, v i j (h i (j+1) x) = h i j (v (i+1) j x)
  lift0 : ∀ x, ∃ t, h 0 4 t = x
  lift1 : ∀ x, h 0 3 x = 0 → ∃ t, h 1 3 t = x
  lift2 : ∀ x, h 1 2 x = 0 → ∃ t, h 2 2 t = x
  lift3 : ∀ x, h 2 1 x = 0 → ∃ t, h 3 1 t = x
  lift4 : ∀ x, h 3 0 x = 0 → ∃ t, h 4 0 t = x
  plane : ∀ x, v 3 0 x = 0 → ∃ t, v 3 1 t = x
  edge : ∀ x, v 2 1 x = 0 → ∃ t, v 2 2 t = x

namespace Diagram

variable (A : Diagram X)

def related (b : X 4 0) (a : X 0 3) : Prop :=
  ∃ (z : X 3 1) (c : X 2 2) (u : X 1 3),
    A.v 3 0 z = A.h 3 0 b ∧ A.v 2 1 c = A.h 2 1 z ∧
    A.v 1 2 u = A.h 1 2 c ∧ A.h 0 3 u = a

def pentads (b : X 4 0) : Prop :=
  ∃ (w : X 5 0) (b' : X 4 1), b = A.h 4 0 w + A.v 4 0 b'

def stabilizers (a : X 0 3) : Prop :=
  ∃ (t : X 1 3) (y : X 0 4), A.v 1 2 t = 0 ∧ a = A.h 0 3 t + A.v 0 3 y

theorem cycle {b : X 4 0} {a : X 0 3} (r : A.related b a) :
    A.v 0 2 a = 0 := by
  obtain ⟨z,c,u,_,_,hu,rfl⟩ := r
  rw [A.sq,hu,A.hh]

theorem from_stabilizers {b : X 4 0} {a : X 0 3}
    (r : A.related b a) (hs : A.stabilizers a) : A.pentads b := by
  obtain ⟨z,c,u,hz,hc,hu,ha⟩ := r
  obtain ⟨t,y,ht,hy⟩ := hs
  obtain ⟨p,hp⟩ := A.lift0 y
  have e1 : A.h 0 3 (u-t-A.v 1 3 p) = 0 := by
    rw [map_sub,map_sub,ha,hy,← A.sq,hp]
    abel
  obtain ⟨q,hq⟩ := A.lift1 _ e1
  have e2 : A.h 1 2 (c-A.v 2 2 q) = 0 := by
    rw [map_sub,← A.sq,hq,map_sub,map_sub,hu,ht,A.vv]
    abel
  obtain ⟨r,hr⟩ := A.lift2 _ e2
  have e3 : A.h 2 1 (z-A.v 3 1 r) = 0 := by
    rw [map_sub,← A.sq,hr,map_sub,hc,A.vv]
    abel
  obtain ⟨s,hss⟩ := A.lift3 _ e3
  have e4 : A.h 3 0 (b-A.v 4 0 s) = 0 := by
    rw [map_sub,← A.sq,hss,map_sub,hz,A.vv]
    abel
  obtain ⟨w,hw⟩ := A.lift4 _ e4
  exact ⟨w,s,by rw [hw]; abel⟩

theorem to_stabilizers {b : X 4 0} {a : X 0 3}
    (r : A.related b a) (hp : A.pentads b) : A.stabilizers a := by
  obtain ⟨z,c,u,hz,hc,hu,ha⟩ := r
  obtain ⟨w,b',hb⟩ := hp
  have e1 : A.v 3 0 (z-A.h 3 1 b') = 0 := by
    rw [map_sub,hz,hb,map_add,A.hh,A.sq]
    abel
  obtain ⟨q,hq⟩ := A.plane _ e1
  have e2 : A.v 2 1 (c-A.h 2 2 q) = 0 := by
    rw [map_sub,hc,A.sq,hq,map_sub,A.hh]
    abel
  obtain ⟨r,hr⟩ := A.edge _ e2
  refine ⟨u - A.h 1 3 r,0,?_,?_⟩
  · rw [map_sub,hu,A.sq,hr,map_sub,A.hh]
    abel
  · rw [map_sub,A.hh,ha,map_zero]; abel

theorem tests {b : X 4 0} {a : X 0 3} (r : A.related b a) :
    A.pentads b ↔ A.stabilizers a :=
  ⟨A.to_stabilizers r,A.from_stabilizers r⟩

theorem descend (a : X 0 3) (ha : A.v 0 2 a = 0)
    (surj : ∀ y, ∃ t, A.h 0 3 t = y)
    (l1 : ∀ x, A.h 0 2 x = 0 → ∃ t, A.h 1 2 t = x)
    (l2 : ∀ x, A.h 1 1 x = 0 → ∃ t, A.h 2 1 t = x)
    (l3 : ∀ x, A.h 2 0 x = 0 → ∃ t, A.h 3 0 t = x) :
    ∃ b, A.related b a := by
  obtain ⟨u,hu⟩ := surj a
  obtain ⟨c,hc⟩ := l1 (A.v 1 2 u) (by rw [← A.sq,hu,ha])
  obtain ⟨z,hz⟩ := l2 (A.v 2 1 c) (by rw [← A.sq,hc,A.vv])
  obtain ⟨b,hb⟩ := l3 (A.v 3 0 z) (by rw [← A.sq,hz,A.vv])
  exact ⟨b,z,c,u,hb.symm,hz.symm,hc.symm,hu⟩

/-- Only the image of the second boundary has to lift in vertex degree
three. For example, it suffices to be supported on the good vertices
where the signed homology in degree two vanishes. -/
theorem ascend (b : X 4 0) (z : X 3 1)
    (hz : A.v 3 0 z = A.h 3 0 b)
    (good : X 2 2 → Prop)
    (edges : ∀ y, A.v 2 0 y = 0 → y = A.h 2 1 z →
      ∃ c, good c ∧ A.v 2 1 c = y)
    (vertices : ∀ c, good c → A.v 1 1 (A.h 1 2 c) = 0 →
      ∃ u, A.v 1 2 u = A.h 1 2 c) :
    ∃ a, A.v 0 2 a = 0 ∧ A.related b a := by
  obtain ⟨c,hg,hc⟩ := edges (A.h 2 1 z) (by rw [A.sq,hz,A.hh]) rfl
  obtain ⟨u,hu⟩ := vertices c hg (by rw [A.sq,hc,A.hh])
  exact ⟨A.h 0 3 u,by rw [A.sq,hu,A.hh],z,c,u,hz,hc,hu,rfl⟩

end Diagram
end BeilinsonSoule.Plane
