import WordClass

/-!
With one extra arrow the signed difference is an actual boundary modulo
common quotients of diagrams, over every field. Every unwanted deletion
vanishes on its own.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I J V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable [FiniteDimensional k V] {A B : I → V ≃ₗ[k] V} {L M : I → Submodule k V}

theorem old_diagrams [Finite I] (h : Layers A B L M) :
    diagram (lifted h) - diagram (standard h) = diagram B - diagram A := by
  let _ := Fintype.ofFinite I
  apply common_eq (s := chart (pieces L)) (t := chart (pieces M))
  refine ⟨chart_injective _,chart_injective _, fun j => ?_⟩
  have hh := bridge_perturb (standard_compat h j) (delta_chart h j)
  obtain ⟨hf,hg,d,_,hd⟩ := hh
  exact ⟨hf,hg,fun w => ⟨_,hd w⟩⟩

theorem side_diagrams [Finite I] (h : Layers A B L M) (i : I) (r : J → Option I)
    (hr : ∀ j, r j ≠ some i) :
    diagram (addArrow (lifted h) ∘ r) = diagram (addArrow (standard h) ∘ r) := by
  let _ := Fintype.ofFinite I
  apply neutral_eq (L := limits k i V)
  intro j
  simp only [Function.comp_apply]
  cases e : r j with
  | none => exact neutral_refl _
  | some a => exact lifted_neutral h (fun t => hr j (by rw [e,t]))

def deletionSum {n : ℕ} (T : Fin (n+1) → V ≃ₗ[k] V) : Classes k (Fin n) :=
  ∑ i : Fin (n+1), ((-1 : ℚ)^i.val) • diagram (T ∘ i.succAbove)

def number {n : ℕ} : Fin (n+1) → Option (Fin n) := Fin.cases none some

theorem number_avoid {n : ℕ} (i j : Fin n) : number (i.succ.succAbove j) ≠ some i := by
  have e : ∀ a : Fin (n+1), number a = some i → a = i.succ := by
    intro a
    refine Fin.cases ?_ (fun u hu => ?_) a
    · simp [number]
    · have h : u = i := by simpa [number] using hu
      exact congrArg Fin.succ h
  exact fun h => Fin.succAbove_ne _ _ (e _ h)

theorem diagram_boundary {n : ℕ} {A B : Fin n → V ≃ₗ[k] V}
    {L M : Fin n → Submodule k V} (h : Layers A B L M) :
    deletionSum (addArrow (lifted h) ∘ number) -
      deletionSum (addArrow (standard h) ∘ number) = diagram B - diagram A := by
  have old : number ∘ (0 : Fin (n+1)).succAbove = some := by
    funext j
    simp [number]
  unfold deletionSum
  rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  have sides (i : Fin n) := side_diagrams h i (number ∘ i.succ.succAbove) (number_avoid i)
  simp only [Function.comp_assoc,sides,sub_self,Finset.sum_const_zero,add_zero,old,
    Fin.val_zero,pow_zero,one_smul]
  exact old_diagrams h

#print axioms old_diagrams
#print axioms side_diagrams
#print axioms number_avoid
#print axioms diagram_boundary

end WeightProof.Recognizable
