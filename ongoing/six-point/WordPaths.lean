import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel

/-!
Recognizable functions on paths with two vertices.
The generator (a,b) traverses arrow a and returns on arrow b.
The two reachable spaces retain the missing colour, even before a return.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I J V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

abbrev Letter (I : Type) := I × I
abbrev Path (I : Type) := List (Letter I)

def step (A : I → V ≃ₗ[k] V) (x : Letter I) : V ≃ₗ[k] V :=
  (A x.1).trans (A x.2).symm

def travel (A : I → V ≃ₗ[k] V) : Path I → V ≃ₗ[k] V
  | [] => LinearEquiv.refl k V
  | x :: t => (travel A t).trans (step A x)

def avoid (i : I) (w : Path I) : Prop :=
  ∀ x ∈ w, x.1 ≠ i ∧ x.2 ≠ i

theorem avoid_cons (i : I) (x : Letter I) (w : Path I) :
    avoid i (x :: w) ↔ (x.1 ≠ i ∧ x.2 ≠ i) ∧ avoid i w := by
  simp [avoid]

def ReadsZero (A : I → V ≃ₗ[k] V) (v : V) (l : V →ₗ[k] k) : Prop :=
  ∀ i w, avoid i w → l (travel A w v) = 0

def fromBase (A : I → V ≃ₗ[k] V) (v : V) (s : Set I) : Submodule k V :=
  Submodule.span k {z | ∃ i ∈ s, ∃ w, avoid i w ∧ travel A w v = z}

def fromOther (A : I → V ≃ₗ[k] V) (v : V) (s : Set I) : Submodule k V :=
  Submodule.span k {z | ∃ i ∈ s, ∃ w, avoid i w ∧ ∃ a : I, a ≠ i ∧ A a (travel A w v) = z}

variable (A : I → V ≃ₗ[k] V) (v : V) {s t : Set I}

theorem fromBase_mono (h : s ⊆ t) : fromBase A v s ≤ fromBase A v t := by
  apply Submodule.span_mono
  rintro _ ⟨i,hi,h'⟩
  exact ⟨i,h hi,h'⟩

theorem fromOther_mono (h : s ⊆ t) : fromOther A v s ≤ fromOther A v t := by
  apply Submodule.span_mono
  rintro _ ⟨i,hi,h'⟩
  exact ⟨i,h hi,h'⟩

theorem fromBase_start (h : s.Nonempty) : v ∈ fromBase A v s := by
  obtain ⟨i,hi⟩ := h
  exact Submodule.subset_span ⟨i,hi,[],by simp [avoid],rfl⟩

theorem fromBase_zero {l : V →ₗ[k] k} (h : ReadsZero A v l) :
    fromBase A v s ≤ LinearMap.ker l := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,_,w,hw,rfl⟩
  exact h i w hw

theorem go_out {j : I} (h : j ∉ s) {x : V} (hx : x ∈ fromBase A v s) :
    A j x ∈ fromOther A v s := by
  suffices hh : fromBase A v s ≤ (fromOther A v s).comap (A j).toLinearMap from hh hx
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,w,hw,rfl⟩
  exact Submodule.subset_span ⟨i,hi,w,hw,j,fun e => h (e.symm ▸ hi),rfl⟩

theorem go_back {j : I} (h : j ∉ s) {x : V} (hx : x ∈ fromOther A v s) :
    (A j).symm x ∈ fromBase A v s := by
  suffices hh : fromOther A v s ≤ (fromBase A v s).comap (A j).symm.toLinearMap from hh hx
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,w,hw,b,hb,rfl⟩
  exact Submodule.subset_span ⟨i,hi,(b,j)::w,(avoid_cons ..).mpr
    ⟨⟨hb,show j ≠ i from fun e => h (e.symm ▸ hi)⟩,hw⟩,rfl⟩

#print axioms avoid_cons
#print axioms fromBase_mono
#print axioms fromOther_mono
#print axioms fromBase_start
#print axioms fromBase_zero
#print axioms go_out
#print axioms go_back

end WeightProof.Recognizable
