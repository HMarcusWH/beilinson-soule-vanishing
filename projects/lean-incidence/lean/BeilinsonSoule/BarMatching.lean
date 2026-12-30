module

public import BeilinsonSoule.BarWreath

/-!
Matched faces in the left-translation convention of ONE-SIMPLEX.
Finiteness is deduced from the equations using one omitted label.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Bar

open Finset Classical

structure Matching (X I G : Type*) [Group G] where
  pos : X → I → G
  neg : X → I → G
  edge : X → Wreath I G
  pair : ∀ i j, i ≠ j → ∀ v, (edge i).shift v * pos j ((edge i).perm v) = neg j v

namespace Matching

variable {X I G : Type*} [Group G] (A : Matching X I G)

def Fits (u : List X) (p : Wreath I G) : Prop :=
  ∀ j ∉ u, ∀ v, p.shift v * A.pos j (p.perm v) = A.neg j v

def Fixes (u : List X) (p : Wreath I G) : Prop :=
  ∀ j ∉ u, ∀ v, p.shift v * A.neg j (p.perm v) = A.neg j v

def In (u : List X) (z : Chain (Wreath I G)) :=
  Over (fun t => ∀ x ∈ t, A.Fits u x) z

variable {u t : List X} {p q : Wreath I G}

theorem fits_edge {i : X} (hi : i ∈ u) : A.Fits u (A.edge i) :=
  fun j hj => A.pair i j (fun e => hj (e ▸ hi))

theorem relax (h : A.Fits t p) (e : t.Sublist u) : A.Fits u p :=
  fun j hj => h j (fun h => hj (e.subset h))

theorem relax_in {z : Chain (Wreath I G)} (h : A.In t z) (e : t.Sublist u) : A.In u z :=
  fun _ hw x hx => A.relax (h _ hw x hx) e

theorem in_d {z : Chain (Wreath I G)} (h : A.In u z) : A.In u (d z) := by
  refine Over.bind h d ?_
  intro w hw
  rw [d_b]
  exact (over_faces w).weaken (fun _ ht x hx => hw x (ht.1.subset hx))

theorem fixes (hp : A.Fits u p) (hq : A.Fits u q) : A.Fixes u (p*q⁻¹) := by
  intro j hj v
  have hh := hq j hj (q.perm.symm (p.perm v))
  simp only [Wreath.mul_shift, Wreath.inv_shift, Wreath.mul_perm, Wreath.inv_perm]
  rw [← hh, Equiv.apply_symm_apply, mul_assoc, inv_mul_cancel_left]
  exact hp j hj v

theorem acts (hp : A.Fixes u p) (hq : A.Fits u q) : A.Fits u (p*q) := by
  intro j hj v
  rw [Wreath.mul_shift, Wreath.mul_perm, mul_assoc, hq j hj, hp j hj]

theorem fixes_mul (hp : A.Fixes u p) (hq : A.Fixes u q) : A.Fixes u (p*q) := by
  intro j hj v
  rw [Wreath.mul_shift, Wreath.mul_perm, mul_assoc, hq j hj, hp j hj]

theorem fixes_inv (hp : A.Fixes u p) : A.Fixes u p⁻¹ := by
  intro j hj v
  rw [Wreath.inv_shift, Wreath.inv_perm]
  have e := hp j hj (p.perm.symm v)
  rw [Equiv.apply_symm_apply] at e
  rw [← e, inv_mul_cancel_left]

variable [Fintype I]

theorem finite_at (P Q : I → G) :
    {g : Wreath I G | ∀ v, g.shift v * P (g.perm v) = Q v}.Finite := by
  refine Set.Finite.of_injOn (f := fun g : Wreath I G => fun i => g.perm i)
    (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ (Set.toFinite _)
  intro a ha b hb eq
  have e : a.perm = b.perm := Equiv.ext (congrFun eq)
  refine Wreath.ext e ?_
  funext i
  have h := ha i
  rw [e] at h
  exact mul_right_cancel (h.trans (hb i).symm)

theorem finite_fit (outside : ∃ j, j ∉ u) : {p | A.Fits u p}.Finite := by
  obtain ⟨j,hj⟩ := outside
  exact (finite_at (A.pos j) (A.neg j)).subset fun _ h => h j hj

theorem finite_fix (outside : ∃ j, j ∉ u) : {p | A.Fixes u p}.Finite := by
  obtain ⟨j,hj⟩ := outside
  exact (finite_at (A.neg j) (A.neg j)).subset fun _ h => h j hj

def pool (t : List X) : Finset (Wreath I G) :=
  if h : ∃ j, j ∉ t then (A.finite_fit h).toFinset else ∅

theorem mem_pool (outside : ∃ j, j ∉ u) : p ∈ A.pool u ↔ A.Fits u p := by
  simp [pool, outside]

theorem pool_nonempty (outside : ∃ j, j ∉ u) (ne : u ≠ []) : (A.pool u).Nonempty := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil u ne
  exact ⟨A.edge i, (A.mem_pool outside).mpr (A.fits_edge hi)⟩

end Matching
end BeilinsonSoule.Bar
