module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Formal specialization on a tree. For a generator localized at one
vertex, reroot there. The other vertices correspond to the edges,
and the two projections agree on this generator. This is the only
tree axiom needed for the linear part.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.LocalRows

open scoped Classical

variable {k C F D V E : Type} [Field k]
  [AddCommGroup C] [Module k C] [AddCommGroup F] [Module k F]
  [AddCommGroup D] [Module k D]

section Rooting

variable (base : C →ₗ[k] F) (vertex : V → C →ₗ[k] F) (edge : E → C →ₗ[k] F)

def Local (x : C) : Prop :=
  ∃ (r : V) (p : E ≃ {v : V // v ≠ r}), vertex r x = base x ∧
    ∀ e, vertex (p e).val x = edge e x

variable [Fintype V] [Fintype E]

def remainder : C →ₗ[k] F :=
  base + (∑ e, edge e) - ∑ v, vertex v

theorem remainder_apply (x : C) :
    remainder base vertex edge x =
      base x + (∑ e, edge e x) - ∑ v, vertex v x := by
  simp only [remainder,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sum_apply]

theorem local_zero {x : C} (h : Local base vertex edge x) :
    remainder base vertex edge x = 0 := by
  obtain ⟨r,p,hr,hp⟩ := h
  have t : (∑ e, edge e x) = ∑ v : {v : V // v ≠ r}, vertex v.val x := by
    refine Eq.trans ?_ (Equiv.sum_comp p (fun v => vertex v.val x))
    exact Finset.sum_congr rfl fun e _ => (hp e).symm
  have s := Fintype.sum_subtype_add_sum_subtype (fun v => v = r) (fun v => vertex v x)
  rw [remainder_apply,t,← hr,← s]
  simp
  rw [show (default : {v : V // v = r}).val = r from (default : {v : V // v = r}).prop, sub_self]

/-- A non-formal cancellation only needs a bag at each end. The
ends may belong to different bags. -/
theorem local_pair {x y : C} (hx : Local base vertex edge x)
    (hy : Local base vertex edge y) :
    remainder base vertex edge (x-y) = 0 := by
  rw [map_sub,local_zero base vertex edge hx,local_zero base vertex edge hy,sub_self]

theorem residual_mem (old : Submodule k F) {s : Set C} {z : C}
    (hz : z ∈ Submodule.span k s)
    (pair : ∀ x ∈ s,
      (base x ∈ old ∧ (∀ v, vertex v x ∈ old) ∧ (∀ e, edge e x ∈ old)) ∨
      ∃ a b, x = a - b ∧ Local base vertex edge a ∧ Local base vertex edge b) :
    remainder base vertex edge z ∈ old := by
  suffices h : Submodule.span k s ≤ old.comap (remainder base vertex edge) from h hz
  refine Submodule.span_le.mpr fun x hx => ?_
  change remainder base vertex edge x ∈ old
  rcases pair x hx with ⟨b,v,e⟩ | ⟨a,b,rfl,ha,hb⟩
  · rw [remainder_apply]
    exact old.sub_mem (old.add_mem b (old.sum_mem fun i _ => e i))
      (old.sum_mem fun i _ => v i)
  rw [local_pair base vertex edge ha hb]
  exact old.zero_mem

/-- Terms with zero deletion and odd inversion can be transported
together. The old affine relations hold formally on every assignment.
For the remaining pairs the alternating tree sum is already zero. -/
theorem residual_cycle (sym old : Submodule k F) {s : Set C} {z : C}
    (hz : z ∈ Submodule.span k s)
    (hs : base z ∈ sym ∧ (∀ v, vertex v z ∈ sym) ∧ (∀ e, edge e z ∈ sym))
    (pair : ∀ x ∈ s,
      (base x ∈ old ∧ (∀ v, vertex v x ∈ old) ∧ (∀ e, edge e x ∈ old)) ∨
      ∃ a b, x = a - b ∧ Local base vertex edge a ∧ Local base vertex edge b) :
    remainder base vertex edge z ∈ sym ⊓ old := by
  refine ⟨?_,residual_mem base vertex edge old hz pair⟩
  rw [remainder_apply]
  exact sym.sub_mem (sym.add_mem hs.1 (sym.sum_mem fun i _ => hs.2.2 i))
    (sym.sum_mem fun i _ => hs.2.1 i)

theorem recombine (eval : F →ₗ[k] D) (target : Submodule k D)
    {z : C} (formal : eval (remainder base vertex edge z) ∈ target)
    (hv : ∀ v, eval (vertex v z) ∈ target)
    (he : ∀ e, eval (edge e z) ∈ target) :
    eval (base z) ∈ target := by
  rw [remainder_apply,map_sub,map_add,map_sum,map_sum] at formal
  have v : (∑ i, eval (vertex i z)) ∈ target := target.sum_mem fun i _ => hv i
  have e : (∑ i, eval (edge i z)) ∈ target := target.sum_mem fun i _ => he i
  have p := target.add_mem formal v
  rw [sub_add_cancel] at p
  have q := target.sub_mem p e
  rwa [add_sub_cancel_right] at q

end Rooting

end BeilinsonSoule.LocalRows
