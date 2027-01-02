import GridSplit

/-!
Test ordinary product homology on pairs of cycles. The representative
map is linear on the whole chain module. It reflects boundaries on
cycles and is natural there after projecting the two output factors.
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

def testBox (d : ℕ) : Chain (G × H) →ₗ[ℚ] Box G H := splitMap.comp (image d)

def act [Group I] (f : G →* I) : Chain G →ₗ[ℚ] Chain I := project.comp (push f)

theorem test_zero {x : Chain (G × H)} (hx : x ∈ Boundary _ d) : testBox d x = 0 :=
  split_bounds (image_boundary hx)

theorem test_difference {x : Chain (G × H)} (hx : x ∈ Cycle _ d) :
    image d x - testBox d x ∈ Bounds G H d := by
  refine split_difference (image_total (graded_le hx.1)) ?_
  rw [image_bd (graded_le hx.1),show bd x = 0 from hx.2,map_zero]

theorem test_iff {x : Chain (G × H)} (hx : x ∈ Cycle _ d) :
    testBox d x = 0 ↔ x ∈ Boundary _ d := by
  refine ⟨fun h => (reflect hx).mp ?_,test_zero⟩
  have he := test_difference hx
  rwa [h,sub_zero] at he

theorem test_push [Group I] [Group J] (f : G →* I) (g : H →* J)
    {x : Chain (G × H)} (hx : x ∈ Cycle _ d) :
    testBox d (push (f.prodMap g) x) = boxMap (act f) (act g) (testBox d x) := by
  have he := split_bounds (box_push_bound f g (test_difference hx))
  rw [map_sub,map_sub,sub_eq_zero] at he
  rw [testBox,LinearMap.comp_apply,image_push,he,splitMap,box_comp]
  rfl

theorem test_induction {V : Type} [AddCommGroup V] [Module ℚ V] (f g : Box G H →ₗ[ℚ] V)
    {x : Chain (G × H)} (hx : x ∈ Degree _ d)
    (h : ∀ p q, p+q = d → ∀ u ∈ Cycle G p, ∀ v ∈ Cycle H q, f (rect u v) = g (rect u v)) :
    f (testBox d x) = g (testBox d x) := by
  unfold testBox image
  simp only [LinearMap.comp_apply]
  rw [split_box (front d x)]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he : a.1.len+a.2.len = d := (Finsupp.mem_supported _ _).mp (front_total hx) ha
  have h1 := project_cycle (N_graded (one_mem a.1))
  have h2 := project_cycle (N_graded (one_mem a.2))
  rw [← rect_one,normalize_rect,splitMap,box_rect,h _ _ he _ h1 _ h2]

theorem act_id (x : Chain G) : act (MonoidHom.id _) x = project x := by
  rw [act,LinearMap.comp_apply,push_id]

theorem act_trivial [Group I] (hd : 0 < d) {x : Chain G} (hx : x ∈ Cycle G d) :
    act (1 : G →* I) x = 0 := by
  have h := DFunLike.congr_fun (fwd_one (G := G) (H := I) hd) (cl d ⟨x,hx⟩)
  rw [fwd_cl,LinearMap.zero_apply,cl_zero] at h
  exact project_boundary h

theorem act_zero_grade {x : Chain G} (hx : x ∈ Cycle G 0) :
    act (1 : G →* G) x = act (MonoidHom.id G) x := by
  have he : push (1 : G →* G) x = x := by
    rw [expand x]
    simp only [map_sum,map_smul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have h := (Finsupp.mem_supported _ _).mp hx.1 hs
    change s.len = 0 ∧ s.head = 1 at h
    cases s with
    | tip a => rw [push_one,Slat.map,MonoidHom.one_apply,show a = 1 from h.2]
    | add a t => simp [len] at h
  rw [act_id,act,LinearMap.comp_apply,he]

#print axioms test_zero
#print axioms test_difference
#print axioms test_iff
#print axioms test_push
#print axioms test_induction
#print axioms act_id
#print axioms act_trivial
#print axioms act_zero_grade

end WeightProof.Grid
