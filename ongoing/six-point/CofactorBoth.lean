import CofactorDeterminants

/-!
Using both lists retains the omitted colour. Every representation in rank strictly below the number of arrows admits a finite model.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Cofactor

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


variable {U : Fin d → Subgroup G} {p : Fin d → G}

theorem shift_both (R : Type) [CommRing R] [Algebra R F]
    (ha : ∀ i, ∃ t, CarriesAllBut U p i t) (h1 : (1:G) ∈ arrows U p)
    (f : G →* Single F m) (e : Fin (m+1) ↪ Fin d)
    (hd : ∀ t ∈ arrows U p, InBase R (f t).val ∧ InBase R (f t⁻¹).val) :
    ∀ t ∈ arrows U p, ∀ v ∈ lattice R (target f U ∘ e),
      (f t).val *ᵥ v ∈ lattice R (target f U ∘ e) ∧
      (f t⁻¹).val *ᵥ v ∈ lattice R (target f U ∘ e) := by
  let L := lattice R (target f U ∘ e)
  let M := lattice R (source f U p ∘ e)
  have fwd (t) (ht : t ∈ arrows U p) : ∀ v ∈ M, (f t).val *ᵥ v ∈ L := by
    obtain ⟨i,hi⟩ := ht
    apply shift_more R e i (forward f hi)
    intro j
    obtain ⟨r,hr⟩ := ha j
    exact ⟨_,forward f hr,(hd _ ⟨j,hr⟩).1⟩
  have bwd (t) (ht : t ∈ arrows U p) : ∀ v ∈ L, (f t⁻¹).val *ᵥ v ∈ M := by
    obtain ⟨i,hi⟩ := ht
    apply shift_more R e i (backward f hi)
    intro j
    obtain ⟨r,hr⟩ := ha j
    exact ⟨_,backward f hr,(hd _ ⟨j,hr⟩).2⟩
  have hl : L ≤ M := by
    intro v hv
    simpa only [inv_one,map_one,Units.val_one,one_mulVec] using bwd 1 h1 v hv
  have hm : M ≤ L := by
    intro v hv
    simpa only [map_one,Units.val_one,one_mulVec] using fwd 1 h1 v hv
  exact fun t ht v hv => ⟨fwd _ ht _ (hl hv),hm (bwd _ ht _ hv)⟩

theorem double_model (k : Type) [Field k] [Algebra k F] (h : DoubleFaces G d)
    (hd : 3 ≤ d) (hm : m < d) (f : G →* Single F m) : Model k f := by
  obtain ⟨U,p,hu,ha,h1,hc⟩ := h
  obtain ⟨K,hK,hdet⟩ := determinant_field k hd hu h1 f
  let e := Fin.castLEEmb hm
  let S := target f U ∘ e
  have hs : ∀ i, (S i).Finite := by
    intro i
    let : Finite (U (e i)) := hu _
    exact finite_cloud f _
  let L := lattice K S
  have hg := shift_both K ha h1 f e hdet
  refine ⟨L.restrictScalars k,(finite_lattice K S hs).restrictScalars,
    standard K S (fun _ => cloud_axis f _),?_⟩
  intro t
  have ht : t ∈ Subgroup.closure (arrows U p) := by rw [hc]; trivial
  induction ht using Subgroup.closure_induction_left with
  | one => intro v hv; rwa [map_one,Units.val_one,one_mulVec]
  | mul_left g h y _ ih =>
    intro v hv
    rw [map_mul,Units.val_mul,← mulVec_mulVec]
    exact (hg g h _ (ih _ hv)).1
  | inv_mul_cancel g h y _ ih =>
    intro v hv
    rw [map_mul,Units.val_mul,← mulVec_mulVec]
    exact (hg g h _ (ih _ hv)).2

#print axioms shift_both
#print axioms double_model

end WeightProof.Cofactor
