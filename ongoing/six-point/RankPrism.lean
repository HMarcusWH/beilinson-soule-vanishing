import FrameRows

/-!
Relative boundaries along a commuting list of translations.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {D : Subgroup G} {I J : Set G} {z : Chain G} {a : G}

def tube (a : G) : Chain G →ₗ[ℚ] Chain G := prism id (· * a)

theorem tube_raw (a : G) (z : Chain G) : raw (tube a z) = shift a z - z - tube a (raw z) := by
  rw [tube,prism_boundary,send_id]
  rfl

theorem tube_shift {b : G} (h : b*a = a*b) (z : Chain G) :
    tube a (shift b z) = shift b (tube a z) :=
  prism_natural id (· * a) (· * b) (· * b) (fun _ => rfl)
    (fun x => by rw [mul_assoc,h,mul_assoc]) z

theorem rel_set (h : I ⊆ J) : rel I ≤ rel J := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b,hb,y,rfl⟩
  exact difference (h hb) y

theorem fixed_set {f : Form G} (h : ∀ b ∈ I, ∀ y, f (shift b y) = f y)
    (hz : z ∈ rel I) : f z = 0 := by
  suffices hh : rel I ≤ LinearMap.ker f from hh hz
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b,hb,y,rfl⟩
  show f (shift b y - y) = 0
  rw [map_sub,h b hb,sub_self]

theorem tube_rel (h : ∀ b ∈ I, b*a = a*b) (hz : z ∈ rel I) : tube a z ∈ rel I := by
  suffices hh : rel I ≤ (rel I).comap (tube a) from hh hz
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b,hb,y,rfl⟩
  change tube a (shift b y - y) ∈ rel I
  rw [map_sub,tube_shift (h b hb)]
  exact difference hb _

theorem tube_extends (h : ∀ b ∈ I, b*a = a*b) (hz : raw z ∈ rel I) :
    raw (tube a z) ∈ rel (insert a I) := by
  rw [tube_raw]
  exact (rel _).sub_mem (difference (Set.mem_insert _ _) _)
    (rel_set (Set.subset_insert _ _) (tube_rel h hz))

#print axioms tube_raw
#print axioms tube_shift
#print axioms rel_set
#print axioms fixed_set
#print axioms tube_rel
#print axioms tube_extends

end WeightProof.Frame
