import ConstantMinimal

/-!
A simple piece over the constants is simple under the algebra of all liftable operators.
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


theorem simple_lifts (h : Atom ρ L) : IsSimpleModule (lifts F L) L := by
  let : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr h.2.1
  apply (isSimpleModule_iff _ _).mpr
  constructor
  intro X
  let Y : Submodule k V := (X.restrictScalars k).map L.subtype
  have hl : Y ≤ L := by
    rintro _ ⟨x,_,rfl⟩
    exact x.prop
  have hi : Invariant ρ Y := by
    rintro i _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha⟩ := acts_on h.1 i
    exact ⟨a • x,X.smul_mem a hx,ha x⟩
  rcases hl.eq_or_lt with he | ht
  · right
    refine top_unique fun x _ => ?_
    have hx : x.val ∈ Y := he.symm ▸ x.prop
    obtain ⟨y,hy,hyx⟩ := hx
    exact (show y = x from Subtype.ext hyx) ▸ (show y ∈ X from hy)
  · left
    have he := h.2.2 _ ht hi
    refine bot_unique fun x hx => ?_
    have hy : x.val ∈ Y := ⟨x,hx,rfl⟩
    rw [he,Submodule.mem_bot] at hy
    rw [Submodule.mem_bot]
    exact Subtype.ext hy

theorem atom_basis [IsAlgClosed k] (h : Atom ρ L) (hL : L.FG)
    (b : Basis (Fin m) k L) :
    LinearIndependent F (fun i => (b i).val) := by
  let : FiniteDimensional k L := (Submodule.fg_iff_finiteDimensional L).mp hL
  let : IsSimpleModule (lifts F L) L := simple_lifts h
  exact independent F L b

#print axioms simple_lifts
#print axioms atom_basis

end WeightProof.Constants
