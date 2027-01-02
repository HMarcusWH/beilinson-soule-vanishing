import Stages

/-!
Stable vanishing in all rational group homology. The contributions from
individual loop groups need not be primitive or Adams eigenvectors.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open PolyRep Stable SixPoint.Elimination
open WeightProof
open scoped Classical

namespace WeightProof.Anchor

open StablePencil WitnessTransfer Stages

variable {F : Type} [Field F] {w d r n m : ℕ} {u : r ≤ n} {v : wedgeRank r ≤ n}
    {z : Chain (SquareGL F r)} {a : Chain (SquareGL F r × SquareGL F r)}
    {b : Chain (SquareGL F n)}

def dying (F : Type) [Field F] (d r : ℕ) : Submodule ℚ (Chain (SquareGL F r)) where
  carrier := {t | ∃ (s : ℕ) (h : r ≤ s), push (SquareGL.pad F h) t ∈ Boundary _ d}
  zero_mem' := ⟨r,le_rfl,by rw [map_zero];exact (Boundary _ _).zero_mem⟩
  add_mem' := by
    rintro x y ⟨p,hp,ex⟩ ⟨q,hq,ey⟩
    have hx := push_boundary (SquareGL.pad F (le_max_left p q)) ex
    have hy := push_boundary (SquareGL.pad F (le_max_right p q)) ey
    rw [push_push,SquareGL.pad_comp_pad] at hx hy
    refine ⟨max p q,hp.trans (le_max_left p q),?_⟩
    rw [map_add]
    exact (Boundary _ _).add_mem hx hy
  smul_mem' := by
    rintro c x ⟨p,hp,ex⟩
    exact ⟨p,hp,by rw [map_smul];exact (Boundary _ _).smul_mem _ ex⟩

theorem boundary_dying : Boundary (SquareGL F r) d ≤ dying F d r :=
  fun _ h => ⟨r,le_rfl,push_boundary _ h⟩

theorem dying_primitive (hz : z ∈ Primitive _ d) :
    z ∈ dying F d r ↔ z ∈ stableKernel F d r := (kernel_iff hz).symm

theorem dying_reflect (h : push (SquareGL.pad F u) z ∈ dying F d n) :
    z ∈ dying F d r := by
  obtain ⟨p,hp,ex⟩ := h
  rw [push_push,SquareGL.pad_comp_pad] at ex
  exact ⟨p,u.trans hp,ex⟩

theorem dying_forward (u : r ≤ n) (h : z ∈ dying F d r) :
    push (SquareGL.pad F u) z ∈ dying F d n := by
  obtain ⟨s,hs,ex⟩ := h
  have hx := push_boundary (SquareGL.pad F (le_max_left s n)) ex
  rw [push_push,SquareGL.pad_comp_pad] at hx
  refine ⟨max s n,le_max_right s n,?_⟩
  rwa [push_push,SquareGL.pad_comp_pad]

#print axioms boundary_dying
#print axioms dying_primitive
#print axioms dying_reflect
#print axioms dying_forward

end WeightProof.Anchor
