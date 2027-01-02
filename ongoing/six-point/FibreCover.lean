import FibreLift

/-!
Covers with finite kernel and finite-index image compose. Combine
finite-index transfer and averaging to obtain a controlled lift.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open WeightProof.Cone

namespace WeightProof.Fibre

variable {G H I J P Q : Type} {d p q : ℕ}

open WeightProof.Anchor

variable [Group G] [Group H] [Group I] {φ : H →* G} {τ : I →* H}

structure Cover (φ : H →* G) : Prop where
  kernel : Finite φ.ker
  image : φ.range.FiniteIndex

theorem cover_id (G : Type) [Group G] : Cover (MonoidHom.id G) := by
  constructor
  · rw [MonoidHom.ker_id]
    infer_instance
  rw [(MonoidHom.id G).range_eq_top_of_surjective (fun a => ⟨a,rfl⟩)]
  infer_instance

theorem cover_index (K : Subgroup G) [K.FiniteIndex] : Cover K.subtype := by
  constructor
  · rw [K.subtype.ker_eq_bot K.subtype_injective]
    infer_instance
  rw [K.range_subtype]
  infer_instance

theorem cover_onto [Finite φ.ker] (h : Function.Surjective φ) : Cover φ := by
  refine ⟨inferInstance,?_⟩
  rw [φ.range_eq_top_of_surjective h]
  infer_instance

theorem finite_composite (h : Finite φ.ker) (k : Finite τ.ker) :
    Finite (φ.comp τ).ker := by
  let f := τ.comp (φ.comp τ).ker.subtype
  apply (MonoidHom.finite_iff_finite_ker_range f).mpr
  constructor
  · let u : f.ker → τ.ker := fun a => ⟨a.val.val,a.property⟩
    exact Finite.of_injective u (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun t : τ.ker => (t.val : I)) e)))
  have he : f.range ≤ φ.ker := by
    rintro a ⟨x,rfl⟩
    exact x.property
  exact Finite.of_injective (Subgroup.inclusion he) (Subgroup.inclusion_injective he)

theorem compose (h : Cover φ) (k : Cover τ) : Cover (φ.comp τ) := by
  refine ⟨finite_composite h.kernel k.kernel,?_⟩
  have := k.image
  have hh : (τ.range ⊔ φ.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  rw [← MonoidHom.map_range,Subgroup.finiteIndex_iff,Subgroup.index_map]
  exact mul_ne_zero hh.index_ne_zero h.image.index_ne_zero

def cost (φ : H →* G) (d : ℕ) :=
  φ.range.index * Nat.card φ.ker ^ (d+1)

theorem cover_cycle (h : Cover φ) {x : Chain G} (hx : x ∈ Cycle G d) :
    ∃ z ∈ Cycle H d, x - push φ z ∈ Boundary G d ∧
      z.support.card ≤ cost φ d * x.support.card := by
  have := h.image
  have : Finite φ.rangeRestrict.ker := by rw [MonoidHom.ker_rangeRestrict]; exact h.kernel
  let _ := Fintype.ofFinite φ.rangeRestrict.ker
  obtain ⟨u,hu,he,hc⟩ := transfer_origin φ.range hx
  obtain ⟨z,hz,hz',hc'⟩ := lift_cycle φ.rangeRestrict_surjective hu
  refine ⟨z,hz,?_,?_⟩
  · rw [← hz',push_push] at he
    exact he
  rw [cost,mul_right_comm,← MonoidHom.ker_rangeRestrict φ,Nat.card_eq_fintype_card]
  exact hc'.trans (Nat.mul_le_mul_right _ hc)

theorem cover_surj (h : Cover φ) (d : ℕ) : Function.Surjective (fwd d φ) := by
  intro x
  obtain ⟨y,rfl⟩ := cl_surj d x
  obtain ⟨z,hz,he,_⟩ := cover_cycle h y.property
  refine ⟨cl d ⟨z,hz⟩,?_⟩
  rw [fwd_cl,eq_comm,← sub_eq_zero,← map_sub,cl_zero]
  exact he

#print axioms cover_id
#print axioms cover_index
#print axioms cover_onto
#print axioms finite_composite
#print axioms compose
#print axioms cover_cycle
#print axioms cover_surj

end WeightProof.Fibre
