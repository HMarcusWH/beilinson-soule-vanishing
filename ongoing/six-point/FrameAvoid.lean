import FrameVectors
import Mathlib.Algebra.Module.Submodule.Union

/-!
Over an infinite field every finite collection of frames shorter
than the ambient dimension has a common point of extension.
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

variable {L : List (Vec F n)}

theorem rows_proper (h : IndependentRows L) (hl : L.length < n) :
    Submodule.span F (points L) ≠ ⊤ := by
  intro he
  have hh := finrank_span_eq_card ((indep_iff L).mp h)
  rw [← points_eq,he,finrank_top,finrank_pi,Fintype.card_fin,Fintype.card_fin] at hh
  omega

theorem rows_extend (h : IndependentRows L) {a : Vec F n}
    (ha : a ∉ Submodule.span F (points L)) : IndependentRows (a::L) := by
  have he : points (a::L) = insert a (points L) := by
    ext x
    exact List.mem_cons
  refine ⟨List.nodup_cons.mpr ⟨fun hm => ha (Submodule.subset_span hm),h.1⟩,?_⟩
  rw [he]
  exact h.2.insert (by rw [Set.image_id];exact ha)

theorem rows_room (F : Type) [Field F] [Infinite F] (hd : d < n) :
    room (vectors F n) d := by
  intro S
  let T := S.filter fun L => IndependentRows L ∧ L.length ≤ d
  let U (L : T) := Submodule.span F (points L.val)
  have hn : ∀ L, U L ≠ ⊤ := by
    intro L
    obtain ⟨_,hl,hk⟩ := Finset.mem_filter.mp (show L.val ∈ T from L.prop)
    exact rows_proper hl (lt_of_le_of_lt hk hd)
  obtain ⟨a,ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U hn
  exact ⟨a,fun L hL hl hk => rows_extend hl
    (ha ⟨L,Finset.mem_filter.mpr ⟨hL,hl,hk⟩⟩)⟩

#print axioms rows_proper
#print axioms rows_extend
#print axioms rows_room

end WeightProof.Frame
