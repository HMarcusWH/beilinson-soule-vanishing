import BasesLists

/-!
Any finite list of configurations can be simultaneously represented in a common rank.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Bases

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


abbrev Equipment (F : Type) [Field F] (n p : ℕ) := Fin p → Single F n

def shaft (F : Type) [Field F] (n : ℕ) (j : Fin p) : Equipment F n p →* Single F n where
  toFun x := x j
  map_one' := rfl
  map_mul' _ _ := rfl

def bundle (F : Type) [Field F] (n p : ℕ) : List (Port F (Equipment F n p)) :=
  List.ofFn fun j : Fin p => ⟨n,shaft F n j⟩

theorem bundle_len (F : Type) [Field F] (n p : ℕ) :
    (bundle F n p).length = p := List.length_ofFn

theorem display_apply (K : List (Equipment F n p)) :
    display d (bundle F n p) K =
      List.ofFn (fun j : Fin p => row (fun i => atFin d K i j)) := by
  rw [display,bundle,List.map_ofFn];rfl

theorem present_stage (x : Fin p → Disc F d) :
    ∃ t, ∀ n ≥ t, ∃ y : Fin (d+1) → Equipment F n p,
      ∀ j, row (fun i => y i j) = x j := by
  choose v hv using fun j => panel_exists (x j)
  let t := Finset.univ.sup (fun j => (v j).dim)
  refine ⟨t,fun n hn => ?_⟩
  have he (j : Fin p) : (v j).dim ≤ n :=
    le_trans (Finset.le_sup (f := fun j => (v j).dim) (Finset.mem_univ j)) hn
  exact ⟨fun i j => raised (v j) (he j) i,fun j => (row_raise _ (he j)).trans (hv j)⟩

theorem present (z : List (Disc F d)) (h : z.length = p) :
    ∃ t, ∀ n ≥ t, ∃ K : List (Equipment F n p), K.length = d+1 ∧ display d (bundle F n p) K = z := by
  subst p
  obtain ⟨t,ht⟩ := present_stage z.get
  refine ⟨t,fun n hn => ?_⟩
  obtain ⟨y,hy⟩ := ht n hn
  refine ⟨List.ofFn y,List.length_ofFn,?_⟩
  rw [display_apply,atFin_ofFn,funext hy,List.ofFn_get]

theorem present_one (z : List (Disc F d)) :
    ∃ n p, ∃ K : List (Equipment F n p), K.length = d+1 ∧ display d (bundle F n p) K = z := by
  obtain ⟨n,hn⟩ := present z rfl
  exact ⟨_,_,hn _ le_rfl⟩

#print axioms bundle_len
#print axioms display_apply
#print axioms present_stage
#print axioms present
#print axioms present_one

end WeightProof.Bases
