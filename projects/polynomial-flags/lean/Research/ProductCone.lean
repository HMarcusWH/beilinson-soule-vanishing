module

public import Research.IncidenceCone
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Product periods in a window of the chain complex. The loop is
written first, so that its cross product reverses the boundary sign.
The local windows are allowed to vary with the level.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.Periods

open BeilinsonSoule.Frames

variable {ι : Type} {K V D : ι → Window} {G B M : Window}

/-- At index i, a loop has been chosen. The three cross maps are the
products with it in the frame and two group complexes. -/
structure Cross (K V D : ι → Window) (G B M : Window) where
  vertex : Arrow G B
  aug : Arrow B M
  small : ∀ i, Arrow (K i) (V i)
  forget : ∀ i, Arrow (V i) (D i)
  stab : ∀ i, Arrow (K i) (D i)
  shuffled : ∀ i, (V i).top →+ B.top
  product : ∀ i, (V i).mid →+ B.mid
  lower : ∀ i, (K i).mid →+ G.mid
  upper : ∀ i, (D i).top →+ M.top
  upperMid : ∀ i, (D i).mid →+ M.mid
  sign : ∀ i w, B.d (shuffled i w) = - product i ((V i).d w)
  sign' : ∀ i u, M.d (upper i u) = - upperMid i ((D i).d u)
  total : ∀ i w, aug.top (shuffled i w) = upper i ((forget i).top w)
  compare : ∀ i a, product i ((small i).mid a) = vertex.mid (lower i a)
  square : ∀ i a, (forget i).mid ((small i).mid a) = (stab i).mid a
  commute : ∀ i a, aug.mid (vertex.mid (lower i a)) = upperMid i ((stab i).mid a)
  cycle : ∀ i a, (K i).e a = 0 → G.e (lower i a) = 0
  lift : ∀ i, Onto (small i)
  reflect : Faithful vertex

variable (s : Cross K V D G B M)

def classCycle (t : Finset ι) (v : G.top) (u : ∀ i, (D i).top) : M.top :=
  s.aug.top (s.vertex.top v) + ∑ i ∈ t, s.upper i (u i)

def Relation (t : Finset ι) (a : ∀ i, (K i).mid)
    (v : G.top) (u : ∀ i, (D i).top) : Prop :=
  (∀ i, (K i).e (a i) = 0) ∧ (∀ i, (D i).d (u i) = (s.stab i).mid (a i)) ∧
  G.d v = ∑ i ∈ t, s.lower i (a i)

theorem closed {t : Finset ι} {a : ∀ i, (K i).mid}
    {v : G.top} {u : ∀ i, (D i).top} (h : Relation s t a v u) :
    M.d (classCycle s t v u) = 0 := by
  rw [classCycle,map_add,s.aug.d,s.vertex.d,h.2.2,map_sum,map_sum,map_sum]
  simp only [s.commute, s.sign', h.2.1, Finset.sum_neg_distrib, add_neg_cancel]

theorem local_correction (i : ι) (L : (V i).mid)
    (h : (V i).e L = 0) (h0 : (s.forget i).mid L = 0) :
    ∃ (a : (K i).mid) (w : (V i).top),
      (K i).e a = 0 ∧
      (D i).d ((s.forget i).top w) = (s.stab i).mid a ∧
      s.product i L - B.d (s.shuffled i w) = s.vertex.mid (s.lower i a) := by
  obtain ⟨a,w,ha,hw⟩ := s.lift i L h
  refine ⟨a,-w,ha,?_,?_⟩
  · rw [hw,map_add,← (s.forget i).d,s.square] at h0
    rw [map_neg,map_neg,eq_neg_of_add_eq_zero_left h0]
  · rw [map_neg,map_neg,s.sign,sub_neg_eq_add,← sub_eq_add_neg,hw,map_add,add_sub_cancel_right,
        s.compare]

theorem reduce (t : Finset ι) (L : ∀ i, (V i).mid)
    (h : ∀ i, (V i).e (L i) = 0) (h0 : ∀ i, (s.forget i).mid (L i) = 0)
    (z : B.top) (hz : B.d z = ∑ i ∈ t, s.product i (L i)) :
    ∃ (a : ∀ i, (K i).mid) (v : G.top) (u : ∀ i, (D i).top) (r : B.top),
       Relation s t a v u ∧ B.d r = 0 ∧
       s.aug.top z = classCycle s t v u + s.aug.top r := by
  choose a w hw using fun i => local_correction s i (L i) (h i) (h0 i)
  let z' := z - ∑ i ∈ t, s.shuffled i (w i)
  have hc : B.d z' = s.vertex.mid (∑ i ∈ t, s.lower i (a i)) := by
    unfold z'
    rw [map_sub, hz, map_sum, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (hw i).2.2
  obtain ⟨v,hv⟩ := s.reflect (∑ i ∈ t, s.lower i (a i))
    (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => s.cycle i _ (hw i).1) ⟨z',hc⟩
  refine ⟨a,v,fun i => (s.forget i).top (w i),z'-s.vertex.top v,
    ⟨fun i => (hw i).1,fun i => (hw i).2.1,hv⟩,?_,?_⟩
  · rw [map_sub,hc,s.vertex.d,hv,sub_self]
  · simp only [z', classCycle, map_sub, map_sum, s.total]
    abel

variable {T : Type} [AddCommGroup T]

theorem onto (target : M.top →+ T)
    (hzero : ∀ r, B.d r = 0 → target (s.aug.top r) = 0)
    (hperiod : ∀ x : T, ∃ (t : Finset ι) (L : ∀ i, (V i).mid) (z : B.top),
        (∀ i, (V i).e (L i) = 0) ∧ (∀ i, (s.forget i).mid (L i) = 0) ∧
        B.d z = ∑ i ∈ t, s.product i (L i) ∧ target (s.aug.top z) = x)
    (x : T) :
    ∃ (t : Finset ι) (a : ∀ i, (K i).mid) (v : G.top) (u : ∀ i, (D i).top),
      Relation s t a v u ∧ M.d (classCycle s t v u) = 0 ∧
      target (classCycle s t v u) = x := by
  obtain ⟨t,L,z,h,h0,hz,rfl⟩ := hperiod x
  obtain ⟨a,v,u,r,hr,hz',eq⟩ := reduce s t L h h0 z hz
  exact ⟨t,a,v,u,hr,closed s hr,by rw [eq,map_add,hzero r hz',add_zero]⟩

end BeilinsonSoule.Periods
