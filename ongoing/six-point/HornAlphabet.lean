import TraceIntegral

/-!
The finite alphabet of normalized face changes and an intrinsic spectral condition.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Horn

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open WeightProof.ConfigK

open WeightProof.TraceWords
variable {a b : ListAt F n (d+1)}

def moveAt (u : Fin (d+2) → Single F n) (i : Fin (d+1)) : normalized u :=
  ⟨u i.succ * (u 0)⁻¹,Subgroup.subset_closure (Set.mem_range_self i)⟩

theorem generation (u : Fin (d+2) → Single F n) :
    Subgroup.closure (Set.range (moveAt u)) = ⊤ := by
  let L := normalized u
  let V := Subgroup.closure (Set.range (moveAt u))
  have he : L ≤ V.map L.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨moveAt u i,Subgroup.subset_closure (Set.mem_range_self i),rfl⟩
  apply top_unique
  intro t _
  obtain ⟨y,hy,hyt⟩ := he t.property
  rwa [← (show y = t from Subtype.ext hyt)]

def RootCheck (u : Fin (d+2) → Single F n) : Prop :=
  ∀ (K : Type) [Field K] [Algebra K F], AlgebraicRoots K (normalized u).subtype
    (Set.range (moveAt u)) (2*(n*n)-1)

theorem root_iff [IsAlgClosed F] (u : Fin (d+2) → Single F n) :
    RootCheck u ↔ Coefficients.Small (normalized u).subtype :=
  ⟨fun h K _ _ => limited_over (Set.finite_range _) (generation u) (h K),
    fun h K _ _ => (finite_test (Set.finite_range _) (generation u)).mp (h K)⟩

theorem normalize_group {U : Subgroup (Single F n)} (h : Tracks U a b) :
    ∃ (u : Fin (d+2) → Single F n), (∀ i, Carries a b i (u i)) ∧ normalized u ≤ U := by
  obtain ⟨v,hv⟩ := h
  choose t ht he using hv
  refine ⟨fun i => t i * v,he,(Subgroup.closure_le _).mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  change t i.succ * v * (t 0 * v)⁻¹ ∈ U
  rw [_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact U.mul_mem (ht _) (U.inv_mem (ht _))

def Spectral (a b : ListAt F n (d+1)) : Prop :=
  ∃ (u : Fin (d+2) → Single F n), (∀ i, Carries a b i (u i)) ∧ RootCheck u

theorem spectral_iff [IsAlgClosed F] : Spectral a b ↔ BoundedEntries a b := by
  constructor
  · rintro ⟨u,hu,hr⟩
    exact ⟨_,tracks_normalized hu,(root_iff u).mp hr⟩
  · rintro ⟨U,hu,h⟩
    obtain ⟨u,hv,he⟩ := normalize_group hu
    exact ⟨u,hv,(root_iff u).mpr fun K _ _ =>
      Coefficients.restrict (h K) (Subgroup.inclusion he)⟩

#print axioms generation
#print axioms root_iff
#print axioms normalize_group
#print axioms spectral_iff

end WeightProof.Horn
