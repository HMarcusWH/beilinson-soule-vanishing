import ConstantLifts

/-!
Selection of a nonzero invariant piece of least dimension over the constant field.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Constants

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


variable [Algebra k F] [Module F V] [IsScalarTower k F V]
  {I : Type} {ρ : I → Module.End F V} {L U : Submodule k V}


def Invariant (ρ : I → Module.End F V) (L : Submodule k V) : Prop :=
  ∀ i, ∀ v ∈ L, ρ i v ∈ L

def Atom (ρ : I → Module.End F V) (L : Submodule k V) : Prop :=
  Invariant ρ L ∧ L ≠ ⊥ ∧ ∀ U < L, Invariant ρ U → U = ⊥

omit [Algebra k F] [IsScalarTower k F V] in
theorem atom_exists (hU : Invariant ρ U) (hne : U ≠ ⊥) (hfin : U.FG) :
    ∃ L : Submodule k V, L.FG ∧ Atom ρ L := by
  let P (n : ℕ) := ∃ L : Submodule k V, L.FG ∧ L ≠ ⊥ ∧ Invariant ρ L ∧ finrank k L = n
  have ha : ∃ n, P n := ⟨_,U,hfin,hne,hU,rfl⟩
  obtain ⟨L,hL,hne,hi,hr⟩ := Nat.find_spec ha
  let : FiniteDimensional k L := (Submodule.fg_iff_finiteDimensional L).mp hL
  refine ⟨L,hL,hi,hne,fun X hx hX => ?_⟩
  by_contra ht
  have hv : FiniteDimensional k X :=
    FiniteDimensional.of_injective (Submodule.inclusion hx.le) (Submodule.inclusion_injective hx.le)
  have he : finrank k X < Nat.find ha := hr ▸ Submodule.finrank_lt_finrank_of_lt hx
  exact Nat.find_min ha he ⟨X,(Submodule.fg_iff_finiteDimensional X).mpr hv,ht,hX,rfl⟩

theorem acts_on (h : Invariant ρ L) (i : I) :
    ∃ a : lifts F L, ∀ x : L, (a • x : L).val = ρ i x.val := by
  let t : Module.End k L := ((ρ i).restrictScalars k).restrict (h i)
  exact ⟨⟨t,ρ i,fun _ => rfl⟩,fun _ => rfl⟩

#print axioms atom_exists
#print axioms acts_on

end WeightProof.Constants
