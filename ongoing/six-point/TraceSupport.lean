import HornField

/-!
An eigenvalue outside the constants needs every colour. Words with too few letters lie in a finite subgroup.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.TraceWords

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


open PolyRep WeightProof.Constants WeightProof.Coefficients
open scoped Pointwise

variable [Algebra k F] {f : G →* Single F n} {g : G →* Single F m}

variable {S : Set G} {a b : ℕ}

variable {U : Fin d → Subgroup G}

theorem missed (h : S ⊆ Cofactor.moves U) (t : G) (ht : t ∈ ball S a) :
    ∃ T : Finset (Fin d), T.card ≤ a ∧ ∀ j ∉ T, t ∈ U j := by
  induction a generalizing t with
  | zero =>
    rw [ball,pow_zero,Set.mem_one] at ht
    subst t
    exact ⟨∅,by simp,fun _ _ => Subgroup.one_mem _⟩
  | succ a ih =>
    rw [ball,pow_succ'] at ht
    obtain ⟨s,hs,t,htu,rfl⟩ := Set.mem_mul.mp ht
    obtain ⟨T,hm,hu⟩ := ih _ htu
    have he (s : G) (hs : s ∈ Cofactor.moves U) :
        ∃ V : Finset (Fin d), V.card ≤ a+1 ∧ ∀ j ∉ V, s*t ∈ U j := by
      obtain ⟨i,hi⟩ := hs
      refine ⟨insert i T,(Finset.card_insert_le _ _).trans (by omega),fun j hj => ?_⟩
      simp only [Finset.mem_insert,not_or] at hj
      exact (U j).mul_mem (hi _ hj.1) (hu _ hj.2)
    rcases hs with rfl | hs | ⟨s,hs,rfl⟩
    · rw [one_mul]; exact ⟨T,by omega,hu⟩
    · exact he _ (h hs)
    · obtain ⟨i,hi⟩ := h hs
      exact he _ ⟨i,fun j hj => (U j).inv_mem (hi _ hj)⟩

theorem finite_eigen (k : Type) [Field k] [Algebra k F] {L : Subgroup G} [Finite L]
    {t : G} (ht : t ∈ L) {x : F} (hx : x ∈ (f t).val.charpoly.roots) :
    IsIntegral k x := by
  let g := f.comp L.subtype
  obtain ⟨A,hA,hg⟩ := Coefficients.entries k (fun y : L => (g y).val)
  have hh : Limited k g := ⟨A,hA,hg⟩
  let z : L := ⟨t,ht⟩
  have he : g z = f t := rfl
  rw [← he] at hx
  exact integral_eigen hh hx

theorem short_integral (k : Type) [Field k] [Algebra k F] (hu : ∀ i, Finite (U i))
    (h : S ⊆ Cofactor.moves U) (ha : a < d) (f : G →* Single F n) :
    AlgebraicRoots k f S a := by
  intro t ht x hx
  obtain ⟨T,hm,hw⟩ := missed h t ht
  obtain ⟨i,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := T) (t := Finset.univ) (by simpa using lt_of_le_of_lt hm ha)
  have := hu i
  exact finite_eigen k (f := f) (L := U i) (t := t) (hw i hi.2) hx

#print axioms missed
#print axioms finite_eigen
#print axioms short_integral

end WeightProof.TraceWords
