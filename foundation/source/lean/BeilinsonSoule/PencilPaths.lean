module

public import BeilinsonSoule.PencilTable
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.Group.Basic

/-!
Sharp support bounds in the signed pencil table. The vertices in this file
are the coordinates after the invertible change in PENCIL-NETWORK.
-/

@[expose] public section

namespace BeilinsonSoule.Pencil

open Finset

def routeRow (a : Route) (j : Fin 6) : Row :=
  ⟨edge a.val j.val, (packed a j).1⟩

def routeRows (a : Route) : Finset Row := univ.image (routeRow a)
def firstRows : Finset Row := univ.image fun a : Route => routeRow a 0

def Determines (A : Type*) (s : Finset Row) : Prop :=
  ∀ v : ℕ → A, (∀ i ∈ s, v (src i.val) = v (dst i.val)) → v 31 = v 0

theorem disjoint {a b : Route} {j k : Fin 6}
    (h : routeRow a j = routeRow b k) : a = b := by
  apply Fin.ext
  exact (packed a j).2.symm.trans ((congrArg (fun r : Row => label r.val) h).trans
    (packed b k).2)

theorem telescoping {A : Type*} (a : Route) (v : ℕ → A)
    (h : ∀ j : Fin 6, v (start a.val j.val) = v (stop a.val j.val)) :
    v 31 = v 0 := by
  obtain ⟨h0,h5,m⟩ := endpoints a
  have move (j : Fin 5) : v (stop a.val j.val) = v (start a.val (j.val+1)) :=
    congrArg v (m j)
  exact (congrArg v h0.symm).trans ((h 0).trans ((move 0).trans
    ((h 1).trans ((move 1).trans ((h 2).trans ((move 2).trans
    ((h 3).trans ((move 3).trans ((h 4).trans ((move 4).trans
    ((h 5).trans (congrArg v h5))))))))))))

theorem determines (A : Type*) (a : Route) : Determines A (routeRows a) := by
  intro v hv
  apply telescoping a
  intro j
  have e : v (src (edge a.val j.val)) = v (dst (edge a.val j.val)) :=
    hv (routeRow a j) (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  unfold start stop
  split <;> first | exact e | exact e.symm

private theorem misses (s : Finset Row) (f : Row → ℕ) {n : ℕ}
    (small : s.card < n) : ∃ k : Fin n, ∀ i ∈ s, f i ≠ k.val := by
  by_contra! h
  have sub : range n ⊆ s.image f := by
    intro k hk
    obtain ⟨i,hi,he⟩ := h ⟨k,mem_range.mp hk⟩
    exact mem_image.mpr ⟨i,hi,he⟩
  have hn := (card_le_card sub).trans card_image_le
  rw [card_range] at hn
  exact (Nat.not_le_of_lt small) hn

theorem lower {A : Type*} [Nontrivial A] {s : Finset Row}
    (h : Determines A s) : 6 ≤ s.card := by
  by_contra! hcard
  obtain ⟨k,hk⟩ := misses s (fun i => lo i.val) hcard
  obtain ⟨x,y,hxy⟩ := exists_pair_ne A
  let v (i : ℕ) := if depth i ≤ k.val then x else y
  have e := h v (by
    intro i hiS
    have hu := hk i hiS
    have hb := (levels i).2.2.1
    dsimp only [v]
    change lo i.val ≠ _ at hu
    unfold lo at hu
    unfold hi lo at hb
    split <;> split <;> first | rfl | omega)
  have hk6 : ¬ 6 ≤ k.val := Nat.not_le_of_gt k.isLt
  simp only [v, terminals.1, terminals.2.1, Nat.zero_le, ite_true, hk6, ite_false] at e
  exact hxy e

theorem shortest (A : Type*) [Nontrivial A] (a : Route) :
    (routeRows a).card = 6 ∧ Determines A (routeRows a) := by
  refine ⟨le_antisymm ?_ (lower (determines A a)),determines A a⟩
  calc
    _ ≤ (univ : Finset (Fin 6)).card := card_image_le
    _ = _ := by simp

theorem survives (A : Type*) (lost : Finset Row) (hc : lost.card < 20) :
    ∃ a : Route, routeRows a ⊆ univ \ lost ∧ Determines A (routeRows a) := by
  obtain ⟨a,ha⟩ := misses lost (fun i => label i.val) hc
  refine ⟨a,?_,determines A a⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_sdiff.mpr ⟨mem_univ _,fun hl => ha _ hl (packed a j).2⟩

theorem cut {A : Type*} [Nontrivial A] : ¬ Determines A (univ \ firstRows) := by
  intro h
  obtain ⟨x,y,hxy⟩ := exists_pair_ne A
  let v (i : ℕ) := if i=31 then x else y
  have e := h v (by
    intro i hi
    have hn := (mem_sdiff.mp hi).2
    have avoid : ¬ (src i.val = 31 ∨ dst i.val = 31) := by
      intro he
      obtain ⟨hl,hr⟩ := top i he
      exact hn (mem_image.mpr ⟨⟨label i.val,hl⟩,mem_univ _,Fin.ext hr⟩)
    simp [v, (not_or.mp avoid).1, (not_or.mp avoid).2])
  exact hxy (by simpa [v] using e)

theorem necessary {A : Type*} {lost : Finset Row}
    (h : ¬ Determines A (univ \ lost)) : 20 ≤ lost.card := by
  by_contra! hc
  obtain ⟨_,hs,hd⟩ := survives A lost hc
  exact h fun v hv => hd v fun i hi => hv i (hs hi)

theorem sharp : firstRows.card = 20 := by
  refine le_antisymm ?_ (necessary (cut (A := Bool)))
  calc
    _ ≤ (univ : Finset Route).card := card_image_le
    _ = _ := by simp [Route]

end BeilinsonSoule.Pencil
