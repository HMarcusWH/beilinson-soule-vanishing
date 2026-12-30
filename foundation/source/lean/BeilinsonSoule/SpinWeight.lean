module

public import BeilinsonSoule.SpinTwo

/-!
Weight two for lists of determinant-one matrices. The alphabet and its
rank both vary. The four-letter bound is obtained by extracting a maximal
independent set of actual input letters.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Spin

open Matrix Unshuffle Finset

variable {F α : Type*} [Field F] (s : α → M F)

def arrow : M F →ₗ[F] W F where
  toFun := gen
  map_add' := by
    intro x y
    have e : adj (x + y) = adj x + adj y := by
      simp only [adj, trace_add, add_smul]
      abel
    simp [gen, fromBlocks_add, e]
  map_smul' := by
    intro k x
    have e : adj (k • x) = k • adj x := by simp [adj, smul_sub, smul_smul]
    simp [gen, fromBlocks_smul, e]

theorem basisLetters :
    ∃ (Z : Finset α) (p : α → α → F), Z.card ≤ 4 ∧
      ∀ a, ∑ i ∈ Z, p a i • s i = s a := by
  classical
  obtain ⟨ι,j,inj,eq,li⟩ := exists_linearIndependent' F s
  have := li.finite
  let := Fintype.ofFinite ι
  have le : Fintype.card ι ≤ 4 := by
    simpa [M, Module.finrank_matrix] using li.fintype_card_le_finrank
  have span (a : α) : ∃ t : ι → F, ∑ i, t i • (s ∘ j) i = s a := by
    rw [← Submodule.mem_span_range_iff_exists_fun F, eq]
    exact Submodule.subset_span (Set.mem_range_self a)
  choose t ht using span
  refine ⟨univ.image j, fun a => Function.extend j (t a) (fun _ => 0),
    card_image_le.trans (by simpa), ?_⟩
  intro a
  rw [sum_image inj.injOn]
  simpa [inj.extend_apply] using ht a

theorem letters :
    ∃ (Z : Finset α) (p : α → α → F), Z.card ≤ 4 ∧ Letters Z p (value s) := by
  obtain ⟨Z,p,le,h⟩ := basisLetters s
  refine ⟨Z,p,le,?_⟩
  intro u a v
  have e : gen (s a) = ∑ i ∈ Z, p a i • gen (s i) := by
    have r := congrArg (arrow (F := F)) (h a)
    simp only [map_sum, map_smul] at r
    exact r.symm
  simp only [value, concat, prod, e, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, trace_sum, trace_smul, smul_eq_mul]

theorem weight [CharZero F] (c : Scale F) (detOne : ∀ a, det (s a) = 1) (w : List α) :
    sumOp c (value s) w = 4 * value s w := by
  obtain ⟨Z,p,le,l⟩ := letters s
  rw [clifford c 2 (law s detOne) (gram s) l le (small s) w]
  ring

end BeilinsonSoule.Spin
