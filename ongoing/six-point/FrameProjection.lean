import FrameAxes
import FrameAction

/-!
A permutation of fixed coordinates is supported on the erased
block. The complementary projector reads which rows have been fixed.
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

def colour (A : List (Fin n)) (i : Fin n) : ℕ := if i ∈ A then 1 else 0

def complement (F : Type) [Field F] (A : List (Fin n)) := Flag.cut F (colour A) 1

theorem complement_left (A : List (Fin n)) (x : Mat F n) (i j : Fin n) :
    ((1-complement F A)*x) i j = if i ∈ A then x i j else 0 := by
  rw [sub_mul,one_mul,Matrix.sub_apply,complement,Flag.cut_left,colour]
  split <;> simp

theorem complement_fixing (F : Type) [Field F] (A : List (Fin n)) :
    Fixing (fixers (vectors F n) (axes F A)) (complement F A) := by
  refine ⟨Flag.cut_sq _ _ _,?_⟩
  intro a
  rw [fixed_rows]
  constructor
  · intro h
    conv => rhs;rw [← mul_one (1 - complement F A)]
    ext i j
    rw [complement_left,complement_left]
    split
    · exact h i ‹_› j
    rfl
  intro he i hi j
  have hh : ((1-complement F A)*a.val) i j =
      ((1-complement F A)*(1 : Mat F n)) i j := by rw [he,mul_one]
  rwa [complement_left,complement_left,ite_eq_left hi,ite_eq_left hi] at hh

theorem complement_perm (A : List (Fin n)) {t : Single F n} {e : Equiv.Perm (Fin n)}
    (ht : ∀ i, rowAct t (axis F i) = axis F (e i))
    (he : ∀ j, j ∉ A → e j = j) :
    t.val * complement F A = complement F A := by
  conv => rhs;rw [← one_mul (complement F A)]
  ext i j
  rw [complement,Flag.cut_right,Flag.cut_right,colour]
  by_cases hj : j ∈ A
  · simp [hj]
  have hij : e i = j ↔ i = j := by
    conv => lhs;rhs;rw [← he j hj]
    exact e.injective.eq_iff
  rw [← axis_row,ht,axis_entry]
  simp [one_apply,hij]

theorem exchange_axes (F : Type) [Field F] {i j : Fin n} {A : List (Fin n)}
    (hn : (i::j::A).Nodup) :
    ∃ t : Single F n, move (vectors F n) t (axes F (i::j::A)) =
      flip (axes F (i::j::A)) ∧
      t.val * complement F (i::j::A) = complement F (i::j::A) := by
  obtain ⟨t,ht⟩ := axis_permute F (Equiv.swap i j)
  refine ⟨t,?_,complement_perm _ ht ?_⟩
  · have hh : (A.map (axis F)).map (rowAct t) = A.map (axis F) := by
      rw [List.map_map,map_fixed_iff]
      intro k hk
      have hi : k ≠ i := fun e => (List.nodup_cons.mp hn).1 (List.mem_cons_of_mem _ (e ▸ hk))
      have hj : k ≠ j := fun e => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (e ▸ hk)
      rw [Function.comp_apply,ht,Equiv.swap_apply_of_ne_of_ne hi hj]
    change (List.map (axis F) (i::j::A)).map (rowAct t) = flip ((i::j::A).map (axis F))
    simp only [List.map_cons,ht,Equiv.swap_apply_left,Equiv.swap_apply_right,flip,hh]
  intro k hk
  simp only [List.mem_cons,not_or] at hk
  exact Equiv.swap_apply_of_ne_of_ne hk.1 hk.2.1

#print axioms complement_left
#print axioms complement_fixing
#print axioms complement_perm
#print axioms exchange_axes

end WeightProof.Frame
