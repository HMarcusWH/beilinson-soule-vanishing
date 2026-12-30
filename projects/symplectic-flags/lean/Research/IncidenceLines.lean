module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Abel

/-!
Prescribing one finite relation among completion lines. The group on
the line acts by affine maps in the chart away from a chosen pole.
Coefficients and the field of the projective line can be different.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.Lines

open Finset
open scoped Classical

variable {ι k : Type} [Field k]

def Good (I : Finset ι) (b : ι → k) : Prop :=
  ∀ s ∈ I.powerset, s.Nonempty → (∑ i ∈ s, b i) ≠ 0

def move (b x : ι → k) (s : Finset ι) (u : k) : k :=
  ∑ j ∈ s, b j * (u - x j)

theorem affine (b x : ι → k) (s : Finset ι) (u : k) :
    move b x s u = (∑ j ∈ s, b j) * u - ∑ j ∈ s, b j * x j := by
  simp only [move, mul_sub, sum_sub_distrib, sum_mul]

theorem fixed {s : Finset ι} {i : ι} (hi : i ∉ s) (b x : ι → k) :
    move b x (insert i s) (x i) = move b x s (x i) := by
  simp only [move, sum_insert hi, sub_self, mul_zero, zero_add]

theorem good_exists (k : Type) [Field k] [Infinite k] (I : Finset ι) :
    ∃ b : ι → k, Good I b := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [Good]⟩
  | @insert i I h ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨t,ht⟩ := exists_notMem (I.powerset.image (fun s => -(∑ j ∈ s, b j)))
    let b' : ι → k := fun j => if i = j then t else b j
    have old : ∀ s ∈ I.powerset, (∑ j ∈ s, b' j) = ∑ j ∈ s, b j := by
      intro s hs
      refine sum_congr rfl fun j hj => ?_
      have e : i ≠ j := by
        intro e
        exact h (e.symm ▸ (mem_powerset.mp hs hj))
      simp [b',e]
    refine ⟨b',?_⟩
    intro s hs ne
    rw [powerset_insert,mem_union] at hs
    rcases hs with hs|hs
    · rw [old s hs]
      exact hb s hs ne
    · obtain ⟨r,hr,he⟩ := mem_image.mp hs
      subst s
      have hi : i ∉ r := fun hp => h (mem_powerset.mp hr hp)
      rw [sum_insert hi,old r hr]
      have ht' : b' i = t := by simp [b']
      rw [ht']
      intro e
      exact ht (mem_image.mpr ⟨r,hr,(eq_neg_of_add_eq_zero_left e).symm⟩)

variable {D M : Type} [Field D] [AddCommGroup M] [Module D M]

theorem cancel (I : Finset ι) {i : ι} (hi : i ∈ I) (b x : ι → k) (v : k → M) :
    ∑ s ∈ I.powerset, ((-1 : D)^s.card) • v (move b x s (x i)) = 0 := by
  classical
  let J := I.erase i
  have nh : ∀ s ∈ J.powerset, i ∉ s :=
    fun s hs h => notMem_erase i I (mem_powerset.mp hs h)
  have cut : Disjoint J.powerset (image (insert i) J.powerset) := by
    refine disjoint_left.mpr ?_
    intro z hz h
    obtain ⟨s,_,rfl⟩ := mem_image.mp h
    exact nh _ hz (mem_insert_self _ _)
  have inj : Set.InjOn (fun s : Finset ι => insert i s) (↑J.powerset : Set (Finset ι)) := by
    intro s hs t ht e
    simpa [erase_insert (nh s hs), erase_insert (nh t ht)] using
      congrArg (fun u : Finset ι => u.erase i) e
  have hI : I.powerset = J.powerset ∪ image (insert i) J.powerset := by
    rw [← powerset_insert,show insert i J = I from insert_erase hi]
  rw [hI,sum_union cut,sum_image inj,← sum_add_distrib]
  exact sum_eq_zero fun s hs => by
    rw [fixed (nh s hs),card_insert_of_notMem (nh s hs),pow_succ]
    simp

theorem extract (I : Finset ι) (b x : ι → k) (v : k → M) (a : ι → D) :
    (∑ i ∈ I, a i) • v 0 =
      -∑ s ∈ I.powerset.erase ∅, ((-1 : D)^s.card) •
        ∑ i ∈ I, a i • v (move b x s (x i)) := by
  classical
  let f := fun s : Finset ι => ((-1 : D)^s.card) •
        ∑ i ∈ I, a i • v (move b x s (x i))
  have hz : ∑ s ∈ I.powerset, f s = 0 := by
    simp only [f,Finset.smul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    exact cancel (D:=D) I hi b x (fun y => a i • v y)
  have h0 : f ∅ = (∑ i ∈ I, a i) • v 0 := by
    simp [f,move,sum_smul]
  rw [← h0]
  have h := sum_erase_add I.powerset f (show ∅ ∈ I.powerset by simp)
  rw [hz] at h
  exact eq_neg_of_add_eq_zero_right h

variable {N : Type} [AddCommGroup N] [Module D N]
variable (L : k → M →ₗ[D] N)

def row (I : Finset ι) (x : ι → k) (a : ι → D) : M →ₗ[D] N :=
  ∑ i ∈ I, a i • L (x i)

omit [Field k] in
theorem row_apply (I : Finset ι) (x : ι → k) (a : ι → D) (v : M) :
    row L I x a v = ∑ i ∈ I, a i • L (x i) v := by
  simp only [row,LinearMap.sum_apply,LinearMap.smul_apply]

/-- Every affine change of the parameter can be absorbed on the input. -/
def Transport : Prop :=
  ∀ c : k, c ≠ 0 → ∀ t : k, ∀ v : M, ∃ w : M, ∀ u : k, L (c*u-t) v = L u w

theorem prescribed [Infinite k] (h : Transport L) (I : Finset ι)
    (x : ι → k) (a : ι → D) (ha : (∑ i ∈ I, a i) ≠ 0) :
    LinearMap.range (row L I x a) = LinearMap.range (L 0) := by
  classical
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [row_apply]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    obtain ⟨w, hw⟩ := h 1 one_ne_zero (-(x i)) v
    exact ⟨w,by simpa using (hw 0).symm⟩
  · rintro _ ⟨v,rfl⟩
    obtain ⟨b,hb⟩ := good_exists k I
    suffices hd : (∑ i ∈ I, a i) • L 0 v ∈ LinearMap.range (row L I x a) by
      simpa only [inv_smul_smul₀ ha] using
        (LinearMap.range (row L I x a)).smul_mem (∑ i ∈ I, a i)⁻¹ hd
    rw [show (∑ i ∈ I, a i) • L 0 v = _ from extract I b x (fun u => L u v) a]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro s hs
    obtain ⟨ne,hs⟩ := mem_erase.mp hs
    apply Submodule.smul_mem
    obtain ⟨w,hw⟩ := h _ (hb s hs (nonempty_iff_ne_empty.mpr ne))
      (∑ j ∈ s, b j * x j) v
    refine ⟨w,?_⟩
    rw [row_apply]
    exact sum_congr rfl fun i _ => by rw [affine,hw]

end BeilinsonSoule.Lines
