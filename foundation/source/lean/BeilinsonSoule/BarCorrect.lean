module

public import BeilinsonSoule.BarTorsor

/-! Recursive finite corrections to the faces of the wreath-product simplex. -/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Bar.Matching

open Finset Classical

variable {X I G : Type*} [Group G] [Fintype I] (A : Matching X I G)

def approx : ℕ → List X → Chain (Wreath I G)
  | 0, _ => 0
  | k+1, u =>
      if 2 ≤ u.length then
        avHead (A.pool u) (b (u.map A.edge) - extend (approx k) (faces u))
      else 0

def h (u : List X) := A.approx u.length u

def corrected (u : List X) := b (u.map A.edge) - extend A.h (faces u)

theorem h_eq (u : List X) :
    A.h u = if 2 ≤ u.length then avHead (A.pool u) (A.corrected u) else 0 := by
  cases u with
  | nil => simp [h, approx]
  | cons x u =>
    rw [h, List.length_cons, approx, corrected]
    have e : extend (A.approx u.length) (faces (x::u)) = extend A.h (faces (x::u)) := by
      refine (over_faces _).ext _ _ ?_
      intro t ht
      have et : t.length = u.length := Nat.succ.inj ht.2
      rw [eval, eval, h, et]
    rw [e, List.length_cons]

@[simp] theorem h_zero : A.h [] = 0 := by simp [h_eq]
@[simp] theorem h_one (x : X) : A.h [x] = 0 := by simp [h_eq]

@[simp] theorem corr_one (x : X) : A.corrected [x] = b [A.edge x] := by
  simp [corrected, faces]

theorem corrected_len_aux {u : List X}
    (ih : ∀ t : List X, t.length < u.length → Len (t.length+1) (A.h t)) :
    Len u.length (A.corrected u) := by
  apply Over.sub
  · exact over_b (by simp)
  · refine (over_faces u).bind (extend A.h) ?_
    intro t ht
    rw [eval, ← ht.2]
    exact ih t (by omega)

theorem h_len (u : List X) : Len (u.length+1) (A.h u) := by
  induction u using WellFounded.induction (measure (List.length (α := X))).wf with
  | h u ih =>
    rw [h_eq]
    split
    · exact len_avHead _ (A.corrected_len_aux (u := u) ih)
    · exact over_zero

theorem corrected_len (u : List X) : Len u.length (A.corrected u) :=
  A.corrected_len_aux fun t _ => A.h_len t

theorem corrected_in_aux {u : List X} (ih : ∀ t : List X, t.length < u.length → A.In t (A.h t)) :
    A.In u (A.corrected u) := by
  apply Over.sub
  · refine over_b ?_
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact A.fits_edge hi
  · refine (over_faces u).bind (extend A.h) ?_
    intro t ht
    rw [eval]
    exact A.relax_in (ih t (by omega)) ht.1

theorem h_in (u : List X) : A.In u (A.h u) := by
  induction u using WellFounded.induction (measure (List.length (α := X))).wf with
  | h u ih =>
    rw [h_eq]
    split
    · exact A.in_avHead (A.corrected_in_aux (u := u) ih)
    · exact over_zero

theorem corrected_in (u : List X) : A.In u (A.corrected u) :=
  A.corrected_in_aux fun t _ => A.h_in t

theorem outside_of_short {w u : List X} (nd : w.Nodup) (lt : u.length < w.length) :
    ∃ j, j ∉ u := by
  by_contra! h
  have sub : w.toFinset ⊆ u.toFinset := by simp [Finset.subset_iff, h]
  have e := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd] at e
  exact lt.not_ge (e.trans (List.toFinset_card_le u))

theorem fill_of_closed {u : List X} (big : 2 ≤ u.length) (out : ∃ j, j ∉ u)
    (cl : coin (d (A.corrected u)) = 0) : coin (d (A.h u)) = coin (A.corrected u) := by
  rw [h_eq, ite_eq_left big]
  exact A.fill_pool out (by rintro rfl; simp at big) (A.corrected_in _) cl

theorem corrected_cycle {u : List X} (nd : u.Nodup) (big : 2 ≤ u.length) :
    coin (d (A.corrected u)) = 0 := by
  induction u using WellFounded.induction (measure (List.length (α := X))).wf with
  | h u ih =>
    by_cases small : u.length = 2
    · obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp small
      simp [corrected, faces, head_b, canon]
    have e : coin (d (extend A.h (faces u))) =
        coin ((push A.edge - (extend A.h).comp d) (faces u)) := by
      refine (over_faces u).ext ((coin.comp d).comp (extend A.h))
        (coin.comp (push A.edge - (extend A.h).comp d)) ?_
      intro t ht
      have bt : 2 ≤ t.length := by omega
      have lt : t.length < u.length := by omega
      have ct := ih t lt (nd.sublist ht.1) bt
      simp only [LinearMap.comp_apply, eval, LinearMap.sub_apply, push_b, d_b]
      exact A.fill_of_closed bt (outside_of_short nd lt) ct
    rw [corrected, map_sub, map_sub, e, LinearMap.sub_apply, LinearMap.comp_apply, d_faces,
      map_zero, sub_zero, d_b, push_faces, sub_self]

theorem h_fills {u : List X} (nd : u.Nodup) (big : 2 ≤ u.length) (out : ∃ j, j ∉ u) :
    coin (d (A.h u)) = coin (A.corrected u) :=
  A.fill_of_closed big out (A.corrected_cycle nd big)

theorem transferred_cycle {u : List X} (nd : u.Nodup) (big : 2 ≤ u.length) :
    Cycle u.length (Wreath.transfer (A.corrected u)) := by
  refine ⟨Wreath.transfer_len (A.corrected_len u), ?_⟩
  rw [Wreath.transfer_d, ← norm_coin, ← Wreath.transfer_coin, A.corrected_cycle nd big,
    map_zero, map_zero, map_zero]

end BeilinsonSoule.Bar.Matching
