module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Synchronization occurs inside one set of allowed places, after all
finitely many earlier levels have been chosen. Compatibility of the
additive orbit maps is a separate hypothesis.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.OneShear

variable {ι W : Type} [AddCommGroup W] [Module ℚ W]

def eventual (P : Finset ι → Submodule ℚ W) : Submodule ℚ W where
  carrier := {x | ∃ s : Finset ι, ∀ t, s ⊆ t → x ∈ P t}
  zero_mem' := ⟨∅,fun _ _ => zero_mem _⟩
  add_mem' := by
    classical
    rintro a b ⟨s,h⟩ ⟨r,k⟩
    exact ⟨s ∪ r,fun t m => (P t).add_mem (h t (Finset.subset_union_left.trans m))
      (k t (Finset.subset_union_right.trans m))⟩
  smul_mem' := by
    rintro a b ⟨s,h⟩
    exact ⟨s,fun t m => (P t).smul_mem a (h t m)⟩

theorem span (P : Finset ι → Submodule ℚ W) (S : Set W)
    (b : ∀ x ∈ S, ∃ s : Finset ι, ∀ t, s ⊆ t → x ∈ P t) :
    Submodule.span ℚ S ≤ eventual P :=
  Submodule.span_le.mpr fun x h => b x h

theorem together {M : Type} (P : Finset ι → M → Prop)
    (s : Finset M) (h : ∀ x ∈ s, ∃ u : Finset ι, ∀ t, u ⊆ t → P t x) :
    ∃ u : Finset ι, ∀ t, u ⊆ t → ∀ x ∈ s, P t x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨u,b⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨v,c⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    refine ⟨u ∪ v,?_⟩
    intro t ht x hx
    rcases Finset.mem_insert.mp hx with rfl | e
    · exact b t (Finset.subset_union_left.trans ht)
    · exact c t (Finset.subset_union_right.trans ht) x e

variable {A C E L M : Type} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup C] [Module ℚ C] [AddCommGroup E] [Module ℚ E]
  [AddCommGroup L] [Module ℚ L] [AddCommGroup M] [Module ℚ M]

theorem crossed (P : Finset ι → Submodule ℚ W) (S : Set A)
    (h : Submodule.span ℚ S = ⊤)
    (π : A →ₗ[ℚ] W) (move : ∀ x ∈ S, π x ∈ eventual P) (a : A) :
    π a ∈ eventual P := by
  have l : Submodule.span ℚ S ≤ (eventual P).comap π :=
    Submodule.span_le.mpr fun x hx => move x hx
  exact l (show a ∈ Submodule.span ℚ S by rw [h]; trivial)

structure Compare (ι W C E L M : Type)
    [AddCommGroup W] [Module ℚ W] [AddCommGroup C] [Module ℚ C]
    [AddCommGroup E] [Module ℚ E] [AddCommGroup L] [Module ℚ L]
    [AddCommGroup M] [Module ℚ M] where
  central : W →ₗ[ℚ] C
  product : LinearMap.ker central →ₗ[ℚ] M
  pair : Finset ι → E →ₗ[ℚ] W
  push : Finset ι → E →ₗ[ℚ] L
  left : Finset ι → L →ₗ[ℚ] C
  right : Finset ι → L →ₗ[ℚ] C
  value : ∀ t, LinearMap.ker (left t - right t) →ₗ[ℚ] M
  commute : ∀ t e, central (pair t e) = left t (push t e) - right t (push t e)
  agree : ∀ t e (w : LinearMap.ker central) (l : LinearMap.ker (left t - right t)),
    pair t e = w.val → push t e = l.val → value t l = product w

variable (B : Compare ι W C E L M)

theorem lift {w : LinearMap.ker B.central} (t : Finset ι)
    (h : w.val ∈ LinearMap.range (B.pair t)) : B.product w ∈ LinearMap.range (B.value t) := by
  obtain ⟨e,he⟩ := h
  have hz : B.push t e ∈ LinearMap.ker (B.left t - B.right t) := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,← B.commute t e,he]
    exact w.property
  exact ⟨⟨B.push t e,hz⟩,B.agree t e w _ he rfl⟩

theorem common (s : Finset M)
    (h : ∀ m ∈ s, ∃ w : LinearMap.ker B.central, B.product w = m ∧
        w.val ∈ eventual (fun t => LinearMap.range (B.pair t))) :
    ∃ u : Finset ι, ∀ t, u ⊆ t → Submodule.span ℚ (↑s : Set M) ≤
      LinearMap.range (B.value t) := by
  have e : ∀ m ∈ s, ∃ u, ∀ t, u ⊆ t → m ∈ LinearMap.range (B.value t) := by
    intro m hm
    obtain ⟨w,rfl,u,k⟩ := h m hm
    exact ⟨u,fun t ht => lift B t (k t ht)⟩
  obtain ⟨u,hu⟩ := together (fun t m => m ∈ LinearMap.range (B.value t)) s e
  exact ⟨u,fun t ht => Submodule.span_le.mpr (hu t ht)⟩

theorem zero_on (s : Finset M)
    (h : ∀ m ∈ s, ∃ w : LinearMap.ker B.central, B.product w = m ∧
        w.val ∈ eventual (fun t => LinearMap.range (B.pair t)))
    (test : ∀ u, ∃ t, u ⊆ t ∧ B.value t = 0) : ∀ m ∈ s, m = 0 := by
  obtain ⟨u,hu⟩ := common B s h
  obtain ⟨t,ht,eq⟩ := test u
  intro m hm
  obtain ⟨z,hz⟩ := hu t ht (Submodule.subset_span (show m ∈ (s : Set M) from hm))
  exact hz.symm.trans (by rw [eq];rfl)

end BeilinsonSoule.OneShear
