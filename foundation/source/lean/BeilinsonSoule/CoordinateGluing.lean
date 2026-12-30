module

public import BeilinsonSoule.CoordinatePairing
public import Mathlib.RingTheory.Ideal.Operations

/-!
Coordinate ideals in a ring. The only hypothesis is that, modulo
any subset of the coordinates, every remaining one is a nonzero
divisor. The product formula gives both relative boundary fillers
and primitives for skew compatible data on pairs of faces.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Coordinate.Faces

open Finset

variable {R I : Type*} [CommRing R] (x : I → R)

def cut (s : Finset I) : Ideal R := s.sup (fun i => Ideal.span {x i})

def Regular := ∀ (s : Finset I) (i : I), i ∉ s → ∀ a : R, x i * a ∈ cut x s → a ∈ cut x s

theorem mono {s t : Finset I} (h : s ⊆ t) : cut x s ≤ cut x t := sup_mono h

theorem coord {s : Finset I} {i : I} (h : i ∈ s) : x i ∈ cut x s :=
  (Ideal.span_singleton_le_iff_mem _).mp (Finset.le_sup (f := fun i => Ideal.span {x i}) h)

variable [DecidableEq I]

theorem cancel_prod (reg : Regular x) (t s : Finset I) (h : Disjoint t s) {a : R}
    (mem : (∏ i ∈ t, x i) * a ∈ cut x s) : a ∈ cut x s := by
  induction t using Finset.induction_on with
  | empty => simpa using mem
  | @insert i t hi ih =>
    rw [prod_insert hi,mul_assoc] at mem
    exact ih (h.mono_left (subset_insert _ _))
      (reg s i (disjoint_left.mp h (mem_insert_self _ _)) _ mem)

theorem product_ideal (reg : Regular x) (t s : Finset I) (h : Disjoint t s) (a : R)
    (mem : ∀ i ∈ t, a ∈ cut x (insert i s)) :
    ∃ b : R, a - (∏ i ∈ t, x i) * b ∈ cut x s := by
  induction t using Finset.induction_on generalizing a with
  | empty => exact ⟨a,by simp⟩
  | @insert i t hi ih =>
    have u := mem i (mem_insert_self _ _)
    rw [cut,sup_insert,Submodule.mem_sup] at u
    obtain ⟨y,hy,z,hz,rfl⟩ := u
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hy
    have g (j : I) (hj : j ∈ t) : b ∈ cut x (insert j s) := by
      have g₁ : i ≠ j := fun e => hi (e.symm ▸ hj)
      have g₂ : i ∉ s := disjoint_left.mp h (mem_insert_self _ _)
      refine reg (insert j s) i (by simp [g₁,g₂]) b ?_
      have k := (cut x (insert j s)).sub_mem (mem j (mem_insert_of_mem hj))
        (mono x (subset_insert _ _) hz)
      simpa using k
    obtain ⟨c,hc⟩ := ih (h.mono_left (subset_insert _ _)) b g
    refine ⟨c,?_⟩
    rw [prod_insert hi,mul_assoc,add_sub_right_comm,← mul_sub]
    exact (cut x s).add_mem ((cut x s).mul_mem_left _ hc) hz

theorem contained (t : Finset I) {i : I} (hi : i ∈ t) (s : Finset I) (b : R) :
    (∏ j ∈ t, x j) * b ∈ cut x (insert i s) := by
  rw [← mul_prod_erase t x hi,mul_assoc]
  exact Ideal.mul_mem_right _ _ (coord x (mem_insert_self _ _))

theorem glue (reg : Regular x) (t s : Finset I) (h : Disjoint t s)
    (u : I → R)
    (mem : ∀ i ∈ t, ∀ j ∈ t, u i - u j ∈ cut x (insert i (insert j s))) :
    ∃ a : R, ∀ i ∈ t, a - u i ∈ cut x (insert i s) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert j t hj ih =>
    have v := h.mono_left (subset_insert j t)
    obtain ⟨a,ha⟩ := ih v fun i hi k hk =>
      mem i (mem_insert_of_mem hi) k (mem_insert_of_mem hk)
    have agree (i : I) (hi : i ∈ t) : a - u j ∈ cut x (insert i (insert j s)) := by
      rw [← sub_add_sub_cancel a (u i) (u j)]
      exact (cut x _).add_mem (mono x (insert_subset_insert i (subset_insert j s)) (ha i hi))
        (mem i (mem_insert_of_mem hi) j (mem_insert_self _ _))
    have dis : Disjoint t (insert j s) := disjoint_insert_right.mpr ⟨hj,v⟩
    obtain ⟨b,hb⟩ := product_ideal x reg t (insert j s) dis _ agree
    refine ⟨a - (∏ i ∈ t, x i)*b,?_⟩
    intro i hi
    rw [sub_right_comm]
    rcases mem_insert.mp hi with rfl|e
    · exact hb
    · exact (cut x _).sub_mem (ha i e) (contained x t e s b)

theorem coboundary (reg : Regular x) (t : Finset I) (b : I → I → R)
    (diag : ∀ i, b i i = 0)
    (skew : ∀ i j, b j i = -b i j)
    (closed : ∀ i j k, b i j + b j k - b i k ∈ cut x {i,j,k}) :
    ∃ a : I → R, ∀ i ∈ t, ∀ j ∈ t, a j - a i - b i j ∈ cut x {i,j} := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert k t hk ih =>
    obtain ⟨a,ha⟩ := ih
    have comp (i : I) (hi : i ∈ t) (j : I) (hj : j ∈ t) :
        a i + b i k - (a j + b j k) ∈ cut x {i,j,k} := by
      have sub : ({i,j} : Finset I) ⊆ {i,j,k} := by
        intro l hl
        simp at hl ⊢
        tauto
      have h := (cut x {i,j,k}).neg_mem
        ((cut x _).add_mem (mono x sub (ha i hi j hj)) (closed i j k))
      convert h using 1
      abel
    obtain ⟨c,hc⟩ := glue x reg t {k} (by simpa using hk) (fun i => a i + b i k) comp
    refine ⟨Function.update a k c,?_⟩
    intro i hi j hj
    rcases mem_insert.mp hi with rfl|u <;> rcases mem_insert.mp hj with rfl|v
    · simp [diag]
    · have h := (cut x _).neg_mem (hc j v)
      rw [Function.update_self,Function.update_of_ne (show j ≠ i from fun e => hk (e ▸ v)),
        skew j i, Finset.pair_comm]
      convert h using 1
      abel
    · rw [Function.update_self,Function.update_of_ne (show i ≠ j from fun e => hk (e ▸ u)),
        sub_sub]
      exact hc i u
    · rw [Function.update_of_ne (show j ≠ k from fun e => hk (e ▸ v)),
        Function.update_of_ne (show i ≠ k from fun e => hk (e ▸ u))]
      exact ha i u j v

end BeilinsonSoule.Coordinate.Faces
