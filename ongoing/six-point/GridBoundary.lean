import GridRetract

/-!
The product comparison detects boundaries. In particular any calculation
with representatives of box homology can be brought back to the original
chain model without a freeness or finiteness hypothesis on the groups.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace WeightProof.Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H]

def Bounds (G H : Type) [Group G] [Group H] (d : ℕ) :=
  (Total G H (d+1)).map boundary

theorem normalize_twice (x : Chain G) : N (N x) = N x := by
  rw [expand x]
  simp only [map_sum,map_smul,N_one,core_of_head (head_core _)]

theorem norm_bd (x : Chain G) : N (bd x) = bd x := by rw [bd_eq,normalize_twice]

theorem normalized (z : Box G H) : normalize (normalize z) = normalize z := by
  rw [split_box z]
  simp only [map_sum,map_smul,← rect_one,normalize_rect,normalize_twice]

theorem normalize_boundary (z : Box G H) : normalize (boundary z) = boundary (normalize z) := by
  rw [split_box z]
  simp only [map_sum,map_smul,← rect_one,normalize_rect,boundary_rect,map_add,norm_bd,bd_N,
    parity_N]

theorem image_boundary {x : Chain (G × H)} (hx : x ∈ Boundary _ d) :
    image d x ∈ Bounds G H d := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨_,image_total (graded_le hy),image_bd (graded_le hy)⟩

theorem back_boundary {z : Box G H} (hz : z ∈ Bounds G H d) :
    N (back d z) ∈ Boundary _ d := by
  obtain ⟨w,hw,rfl⟩ := hz
  refine ⟨_,N_graded (back_degree hw),?_⟩
  rw [bd_N,bd_eq,back_differential hw,Nat.add_sub_cancel,
    ← back_normalize d (boundary w),normalize_boundary,boundary_normalize,
    back_normalize]

theorem reflect {x : Chain (G × H)} (hx : x ∈ Cycle _ d) :
    image d x ∈ Bounds G H d ↔ x ∈ Boundary _ d := by
  refine ⟨fun h => ?_,image_boundary⟩
  have hh := back_boundary h
  rw [image,LinearMap.comp_apply,back_normalize] at hh
  have := (Boundary _ d).add_mem (retract_cycle hx) hh
  change x - N (turn d x) + N (turn d x) ∈ _ at this
  rwa [sub_add_cancel] at this

theorem box_push_bd [Group I] [Group J] (f : G →* I) (g : H →* J) (z : Box G H) :
    boundary (boxMap (push f) (push g) z) = boxMap (push f) (push g) (boundary z) := by
  have hh (x : Chain G) : parity (push f x) = push f (parity x) := parity_send f x
  rw [split_box z]
  simp only [map_sum,map_smul,← rect_one,boundary_rect,box_rect,map_add,bd_push,hh]

theorem box_push_bound [Group I] [Group J] (f : G →* I) (g : H →* J)
    {z : Box G H} (hz : z ∈ Bounds G H d) : boxMap (push f) (push g) z ∈ Bounds I J d := by
  obtain ⟨w,hw,rfl⟩ := hz
  exact ⟨_,along_total f g hw,box_push_bd f g w⟩

#print axioms normalize_twice
#print axioms norm_bd
#print axioms normalized
#print axioms normalize_boundary
#print axioms image_boundary
#print axioms back_boundary
#print axioms reflect
#print axioms box_push_bd
#print axioms box_push_bound

end WeightProof.Grid
