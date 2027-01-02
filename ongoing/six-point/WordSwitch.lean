import WordMixed

/-!
Insert one common copy of the arrow that is about to change. On the
face omitting that position both lists agree literally. All other
unwanted deletions reduce to mixed lists on a proper set of colours.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}

def switched (A B : Fin n → V ≃ₗ[k] V) (m : ℕ) (a : Fin n) : V ≃ₗ[k] V :=
  if a.val < m then B a else A a

def repeatAt (A B : Fin n → V ≃ₗ[k] V) (j : Fin n) (m : ℕ) :
    Option (Fin n) → V ≃ₗ[k] V
  | none => A j
  | some a => switched A B m a

variable {A B : Fin n → V ≃ₗ[k] V}

theorem repeat_omitted (A B : Fin n → V ≃ₗ[k] V) (j : Fin n)
    (r : Fin n → Option (Fin n)) (hr : ∀ a, r a ≠ some j) :
    repeatAt A B j (j.val+1) ∘ r = repeatAt A B j j.val ∘ r := by
  funext a
  simp only [Function.comp_apply]
  cases he : r a with
  | none => rfl
  | some b =>
    have h : b ≠ j := fun e => hr a (by rw [he,e])
    have eq : b.val < j.val+1 ↔ b.val < j.val := by omega
    simp [repeatAt,switched,eq]

variable [FiniteDimensional k V]

theorem repeat_other (h : Mixed A B) (i j : Fin n) (hj : j ≠ i)
    (r : Fin n → Option (Fin n)) (hr : ∀ a, r a ≠ some i) (m : ℕ) :
    diagram (repeatAt A B j m ∘ r) = diagram (A ∘ fun a => (r a).getD j) := by
  apply h i
  · intro a
    cases he : r a with
    | none => exact hj
    | some b => exact fun e => hr a (by rw [he,show b = i from e])
  · intro a
    simp only [Function.comp_apply]
    cases he : r a with
    | none => exact Or.inl rfl
    | some b =>
      change switched A B m b = A b ∨ switched A B m b = B b
      unfold switched
      split
      · exact Or.inr rfl
      · exact Or.inl rfl

theorem repeat_side (h : Mixed A B) (i j : Fin n)
    (r : Fin n → Option (Fin n)) (hr : ∀ a, r a ≠ some i) :
    diagram (repeatAt A B j (j.val+1) ∘ r) = diagram (repeatAt A B j j.val ∘ r) := by
  by_cases e : j = i
  · subst i
    rw [repeat_omitted A B j r hr]
  · exact (repeat_other h i j e r hr _).trans (repeat_other h i j e r hr _).symm

theorem repeat_step (h : Mixed A B) (j : Fin n) :
    deletionSum (repeatAt A B j (j.val+1) ∘ number) -
      deletionSum (repeatAt A B j j.val ∘ number) =
    diagram (switched A B (j.val+1)) - diagram (switched A B j.val) := by
  have old : number ∘ (0 : Fin (n+1)).succAbove = some := by
    funext a
    simp [number]
  unfold deletionSum
  rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  have sides (i : Fin n) := repeat_side h i j (number ∘ i.succ.succAbove) (number_avoid i)
  simp only [Function.comp_assoc,sides,sub_self,Finset.sum_const_zero,add_zero,old,
    Fin.val_zero,pow_zero,one_smul]
  rfl

theorem mixed_boundary (h : Mixed A B) :
    ∑ j : Fin n, (deletionSum (repeatAt A B j (j.val+1) ∘ number) -
      deletionSum (repeatAt A B j j.val ∘ number)) = diagram B - diagram A := by
  simp only [repeat_step h]
  rw [Fin.sum_univ_eq_sum_range
       (fun m => diagram (switched A B (m+1)) - diagram (switched A B m)) n,
    Finset.sum_range_sub (fun m => diagram (switched A B m))]
  have first : switched A B 0 = A := by funext a; simp [switched]
  have last : switched A B n = B := by funext a; simp [switched,a.isLt]
  rw [first,last]

theorem small_boundary (h : ShortTest A B) :
    ∃ U Z : Fin n → Fin (n+1) → V ≃ₗ[k] V,
      ∑ j, (deletionSum (Z j) - deletionSum (U j)) = diagram B - diagram A :=
  ⟨_,_,mixed_boundary (mixed_of_short h)⟩

#print axioms repeat_omitted
#print axioms repeat_other
#print axioms repeat_side
#print axioms repeat_step
#print axioms mixed_boundary
#print axioms small_boundary

end WeightProof.Recognizable
