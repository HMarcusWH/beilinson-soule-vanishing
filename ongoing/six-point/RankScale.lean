import RankGeneral
import RankDifferences

/-!
A general-position list remains general after a nonzero change of scale at any position. An extra row above the coordinate frame has no zero entries.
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


variable {K L : List (Vec F n)} {a : Vec F n}

theorem head_outside (hl : IndependentRows (a::L)) : a ∉ Submodule.span F (points L) := by
  have he : points (a::L) = insert a (points L) := by ext x; exact List.mem_cons
  have ht := hl.2
  rw [he,linearIndepOn_insert (show a ∉ points L from (List.nodup_cons.mp hl.1).1),
    Set.image_id] at ht
  exact ht.2

theorem general_scale (hl : General (a::L)) {c : F} (hc : c ≠ 0) : General ((c • a)::L) := by
  intro J hJ hj
  cases hJ with
  | cons _ h => exact hl _ (List.Sublist.cons _ h) hj
  | cons_cons _ h =>
    have h' := hl _ (List.Sublist.cons_cons _ h) hj
    refine rows_extend (indep_sub (List.Sublist.cons _ (List.Sublist.refl _)) h') ?_
    intro hm
    have hh := Submodule.smul_mem _ c⁻¹ hm
    rw [inv_smul_smul₀ hc] at hh
    exact head_outside h' hh

theorem general_middle (I : List (Vec F n)) (hl : General (I ++ a::L)) {c : F}
    (hc : c ≠ 0) : General (I ++ (c • a)::L) :=
  general_perm List.perm_middle (general_scale (general_perm List.perm_middle.symm hl) hc)

def scaledPairs (c : Fin n → F) (A : List (Fin n)) :=
  A.map fun i => (axis F i, c i • axis F i)

theorem primary (c : Fin n → F) (A : List (Fin n)) :
    (scaledPairs c A).map Prod.fst = axes F A := by
  simp [scaledPairs,axes,Function.comp_def]

theorem corner_general {c : Fin n → F} (hc : ∀ i, c i ≠ 0) {A : List (Fin n)}
    (hk : corner (scaledPairs c A) K) (hl : General (L ++ axes F A)) : General (L ++ K) := by
  induction A generalizing L K with
  | nil =>
    change K = [] at hk
    subst K
    exact hl
  | cons i A ih =>
    obtain ⟨x,J,rfl,hx,hJ⟩ := hk
    change General (L ++ axis F i :: axes F A) at hl
    have hm : General (L ++ x :: axes F A) := by
      rcases hx with rfl | rfl
      · exact hl
      · exact general_middle L hl (hc i)
    simpa using ih (L := L ++ [x]) hJ (by simpa using hm)

theorem extra_nonzero (hl : General (a :: axes F (List.finRange n))) (i : Fin n) : a i ≠ 0 := by
  let A := (List.finRange n).erase i
  have hA : A.Sublist (List.finRange n) := List.erase_sublist
  have he : A.length = n-1 := by
    simp [A,List.length_erase_of_mem]
  have hi := head_outside (hl _ (List.Sublist.cons_cons a (hA.map (axis F)))
    (by rw [List.length_cons,List.length_map,he];have := i.isLt;omega))
  intro hz
  have eq : a = ∑ j : Fin n, a j • axis F j := by
    funext j
    simp [Finset.sum_apply,axis_entry,Matrix.one_apply]
  apply hi
  rw [eq]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  by_cases hj : j = i
  · rw [hj,hz,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact List.mem_map.mpr ⟨j,(List.mem_erase_of_ne hj).mpr (List.mem_finRange _),rfl⟩

#print axioms head_outside
#print axioms general_scale
#print axioms general_middle
#print axioms primary
#print axioms corner_general
#print axioms extra_nonzero

end WeightProof.Frame
