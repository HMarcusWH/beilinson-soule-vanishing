module

public import Research.GridBoxes
public import Mathlib.Algebra.Module.Pi

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BeilinsonSoule.Grids

open Finset Submodule

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]
variable (e : G → V)

/-- The subspace of second differences, with e normalized to vanish at the origin. -/
def Quad : Submodule ℚ V :=
  span ℚ (Set.range fun p : G × G => e (p.1+p.2)-e p.1-e p.2)

def Mass : Submodule ℚ V := span ℚ (Set.range e)

def law (s : Table G) : Table V := fun i j => e (s i j)

/-- Signed changes in the nine marginal laws of a balanced grid. -/
def Reach : Submodule ℚ (Table V) :=
  span ℚ (Set.range fun s : {A : Table G // Bal A} => law e s.val)

theorem second (a b : G) : e (a+b)-e a-e b ∈ Quad e :=
  subset_span (Set.mem_range_self (f := fun p : G × G => e (p.1+p.2)-e p.1-e p.2) (a,b))

theorem point {s : Table G} (h : Bal s) : law e s ∈ Reach e :=
  subset_span (Set.mem_range_self (f := fun s : {A : Table G // Bal A} =>
    law e s.val) ⟨s,h⟩)

theorem isolate (he : e 0 = 0) (i j : I) (x y : G) :
    atom i j (e (x+y)-e x-e y) ∈ Reach e := by
  obtain ⟨u,u',hu,hu',huu⟩ := spare i
  obtain ⟨v,v',hv,hv',hvv⟩ := spare j
  let s := box i u j v x
  let t := box i u' j v' y
  have hs : Bal s := bal_box _ _ _ _ _
  have ht : Bal t := bal_box _ _ _ _ _
  have hid : atom i j (e (x+y)-e x-e y) = law e (s+t) - law e s - law e t := by
    funext a b
    simp only [atom, Pi.sub_apply, law, Pi.add_apply]
    split
    · next H =>
        rw [← H.1, ← H.2, show s i j = x from box_corner hu hv _,
          show t i j = y from box_corner hu' hv' _]
    · next H =>
        by_cases Hs : s a b = 0
        · simp [Hs, he]
        have Ht : t a b = 0 := by
          by_contra hn
          exact H (boxes_meet huu hvv Hs hn)
        simp [Ht,he]
  rw [hid]
  exact (Reach e).sub_mem ((Reach e).sub_mem (point e (bal_add hs ht))
    (point e hs)) (point e ht)

theorem isolate_quad (he : e 0 = 0) (i j : I) {v : V} (hv : v ∈ Quad e) :
    atom i j v ∈ Reach e := by
  unfold Quad at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a,b⟩,rfl⟩ := hx
    exact isolate e he i j a b
  | zero =>
    rw [show atom i j (0:V) = 0 by funext a b; simp [atom]]
    exact (Reach e).zero_mem
  | add x y _ _ hx hy =>
    have H : atom i j (x+y) = atom i j x + atom i j y := by
      funext a b
      simp only [atom, Pi.add_apply]
      split <;> simp
    rw [H]
    exact (Reach e).add_mem hx hy
  | smul r x _ hx =>
    have H : atom i j (r • x) = r • atom i j x := by
      funext a b
      simp only [atom, Pi.smul_apply]
      split <;> simp
    rw [H]
    exact (Reach e).smul_mem r hx

theorem all_quad (he : e 0 = 0) {A : Table V} (h : ∀ i j, A i j ∈ Quad e) :
    A ∈ Reach e := by
  rw [← atom_sum A]
  exact (Reach e).sum_mem fun i _ => (Reach e).sum_mem fun j _ =>
    isolate_quad e he i j (h i j)

end BeilinsonSoule.Grids
