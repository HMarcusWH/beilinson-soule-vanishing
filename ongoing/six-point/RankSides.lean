import RankScale
import RankTop
import TorusSubgroup

/-!
The corners of a box over a coordinate frame. Every direction acts through the same commutative diagonal subgroup.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Matrix Module WeightProof.Polar

variable {F : Type} [Field F] {m : ℕ}


variable {K : List (Vec F n)} {c : Fin n → F} {A : List (Fin n)} {i : Fin n}

theorem different_axis {j : Fin n} (h : j ≠ i) {x : Vec F n}
    (hx : x = axis F j ∨ x = c j • axis F j) : x i = 0 := by
  rcases hx with rfl | rfl <;> simp [axis_entry,h]

theorem corner_zero (hk : corner (scaledPairs c A) K) (hi : i ∉ A) :
    ∀ x ∈ K, x i = 0 := by
  induction A generalizing K with
  | nil =>
    change K = [] at hk
    simp [hk]
  | cons j A ih =>
    obtain ⟨x,J,rfl,hx,hJ⟩ := hk
    simp only [List.mem_cons,not_or] at hi
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact different_axis (Ne.symm hi.1) hx
    · exact ih hJ hi.2 _ hy

theorem corner_unique (ha : A.Nodup) (hk : corner (scaledPairs c A) K)
    {y : Vec F n} (hy : y ∈ K) (hn : y i ≠ 0) :
    ∃ I J, K = I ++ y::J ∧ ∀ x ∈ I ++ J, x i = 0 := by
  induction A generalizing K with
  | nil =>
    change K = [] at hk
    simp [hk] at hy
  | cons j A ih =>
    obtain ⟨x,T,rfl,hx,hT⟩ := hk
    obtain ⟨hj,ha⟩ := List.nodup_cons.mp ha
    rcases List.mem_cons.mp hy with rfl | hy
    · have he : j = i := by_contra fun h => hn (different_axis h hx)
      subst j
      exact ⟨[],T,rfl,corner_zero hT hj⟩
    · have hji : j ≠ i := fun h => hn (corner_zero hT (h ▸ hj) _ hy)
      obtain ⟨I,J,rfl,h⟩ := ih ha hT hy
      refine ⟨x::I,J,rfl,fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact different_axis hji hx
      · exact h u hu

theorem scale_axis {b : F} (hb : b ≠ 0) (i : Fin n) :
    ∃ a ∈ Torus.axis F n, rowAct a (b • axis F i) = axis F i ∧
      ∀ j, j ≠ i → rowAct a (axis F j) = axis F j := by
  let u (j : Fin n) := if j = i then Units.mk0 b hb else 1
  have hh : LinearIndependent F (axis (n := n) F) := (Pi.basisFun F _).linearIndependent
  obtain ⟨a,ha⟩ := row_transport (hh.units_smul u) hh
  have hv : rowAct a (b • axis F i) = axis F i := by
    simpa [u,Pi.smul_apply,Units.smul_def] using ha i
  have ht : ∀ j, j ≠ i → rowAct a (axis F j) = axis F j := by
    intro j h
    simpa [u,Pi.smul_apply,h] using ha j
  refine ⟨a,?_,hv,ht⟩
  intro j k h
  rw [← axis_row]
  by_cases hj : j = i
  · subst j
    rw [rowAct,smul_vecMul] at hv
    have hu := congrFun hv k
    rw [Pi.smul_apply,smul_eq_mul,axis_entry,Matrix.one_apply,ite_eq_right h] at hu
    exact (mul_eq_zero.mp hu).resolve_left hb
  · rw [ht j hj,axis_entry,Matrix.one_apply,ite_eq_right h]

theorem sides (hc : ∀ i, c i ≠ 0) (ha : A.Nodup) :
    AxisBox (arbitraryRows F n) (Torus.axis F n) (scaledPairs c A) := by
  induction A with
  | nil => exact .nil
  | cons i A ih =>
    obtain ⟨hi,ha⟩ := List.nodup_cons.mp ha
    obtain ⟨a,hg,he,ht⟩ := scale_axis (hc i) i
    refine .side (ih ha) hg he ?_
    intro J hJ
    change J.map (rowAct a) = J
    suffices h : ∀ x ∈ J, rowAct a x = x by
      exact (map_fixed_iff (rowAct a) id J).mpr h |>.trans (List.map_id _)
    clear ha ih
    clear * - hi hJ ht
    induction A generalizing J with
    | nil =>
      change J = [] at hJ
      simp [hJ]
    | cons j A ih =>
      obtain ⟨x,T,rfl,hx,hT⟩ := hJ
      simp only [List.mem_cons,not_or] at hi
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rcases hx with rfl | rfl
        · exact ht j (Ne.symm hi.1)
        · rw [rowAct,smul_vecMul,← rowAct,ht j (Ne.symm hi.1)]
      · exact ih hi.2 T hT _ hy

#print axioms different_axis
#print axioms corner_zero
#print axioms corner_unique
#print axioms scale_axis
#print axioms sides

end WeightProof.Frame
