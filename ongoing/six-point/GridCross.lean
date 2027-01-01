import GridDetect

/-! The external product on full rational group homology. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace WeightProof.Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H]

def shuffle (d : ℕ) : Box G H →ₗ[ℚ] Chain (G × H) := N.comp (back d)

theorem shuffle_cycle {z : Box G H} (hz : z ∈ Total G H d) (he : boundary z = 0) :
    shuffle d z ∈ Cycle _ d := by
  refine ⟨N_graded (back_degree hz),?_⟩
  change bd (N (back d z)) = 0
  rw [bd_N,bd_eq,back_differential hz,← back_normalize _ (differential z),
    ← boundary_normalize,← normalize_boundary,he,map_zero,map_zero,map_zero]

theorem shuffle_rect (e : p+q=d) {x : Chain G} {y : Chain H}
    (hx : x ∈ Cycle G p) (hy : y ∈ Cycle H q) : shuffle d (rect x y) ∈ Cycle _ d := by
  subst d
  apply shuffle_cycle (rect_total (graded_le hx.1) (graded_le hy.1))
  rw [boundary_rect,show bd x = 0 from hx.2,show bd y = 0 from hy.2,map_zero,map_zero,
    LinearMap.zero_apply,zero_add]

theorem shuffle_left (e : p+q=d) {x : Chain G} {y : Chain H}
    (hx : x ∈ Boundary G p) (hy : y ∈ Cycle H q) : shuffle d (rect x y) ∈ Boundary _ d := by
  obtain ⟨t,ht,rfl⟩ := hx
  apply back_boundary
  refine ⟨rect t y,?_,?_⟩
  · rw [show d+1 = p+1+q by omega]
    exact rect_total (graded_le ht) (graded_le hy.1)
  rw [boundary_rect,show bd y = 0 from hy.2,map_zero,add_zero]

theorem shuffle_right (e : p+q=d) {x : Chain G} {y : Chain H}
    (hx : x ∈ Cycle G p) (hy : y ∈ Boundary H q) : shuffle d (rect x y) ∈ Boundary _ d := by
  obtain ⟨t,ht,rfl⟩ := hy
  apply back_boundary
  refine ⟨rect (parity x) t,?_,?_⟩
  · rw [show d+1 = p+(q+1) by omega]
    exact rect_total (parity_degree (graded_le hx.1)) (graded_le ht)
  rw [boundary_rect,parity_parity,parity_apply (graded_le hx.1),map_smul,
    show bd x = 0 from hx.2,smul_zero,map_zero,LinearMap.zero_apply,zero_add]

def crossCycles (e : p+q=d) : Cycle G p →ₗ[ℚ] Cycle H q →ₗ[ℚ] Hom (G × H) d where
  toFun x := (cl d).comp (((shuffle d).comp ((rect x.val).comp (Cycle H q).subtype)).codRestrict
    (Cycle _ d) (fun y => shuffle_rect e x.property y.property))
  map_add' x y := by
    refine LinearMap.ext fun t => ?_
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearMap.comp_apply,← map_add]
    apply congrArg (cl d)
    apply Subtype.ext
    change shuffle d (rect (x.val+y.val) t.val) =
      shuffle d (rect x.val t.val) + shuffle d (rect y.val t.val)
    rw [map_add,LinearMap.add_apply,map_add]
  map_smul' c x := by
    refine LinearMap.ext fun t => ?_
    rw [RingHom.id_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,← map_smul]
    apply congrArg (cl d)
    apply Subtype.ext
    change shuffle d (rect (c • x.val) t.val) = c • shuffle d (rect x.val t.val)
    rw [map_smul,LinearMap.smul_apply,map_smul]

def crossOne (e : p+q=d) : Cycle G p →ₗ[ℚ] Hom H q →ₗ[ℚ] Hom (G × H) d where
  toFun x := (Reln H q).liftQ (crossCycles e x) (by
    intro y hy
    exact (cl_zero d ⟨_,shuffle_rect e x.property y.property⟩).mpr (shuffle_right e x.property hy))
  map_add' x y := by
    refine LinearMap.ext fun t => ?_
    obtain ⟨z,rfl⟩ := cl_surj q t
    exact DFunLike.congr_fun (map_add (crossCycles (G := G) (H := H) e) x y) z
  map_smul' c x := by
    refine LinearMap.ext fun t => ?_
    obtain ⟨z,rfl⟩ := cl_surj q t
    exact DFunLike.congr_fun (map_smul (crossCycles (G := G) (H := H) e) c x) z

def cross (e : p+q=d) : Hom G p →ₗ[ℚ] Hom H q →ₗ[ℚ] Hom (G × H) d :=
  (Reln G p).liftQ (crossOne e) (by
    intro x hx
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun t => ?_
    obtain ⟨z,rfl⟩ := cl_surj q t
    exact (cl_zero d ⟨_,shuffle_rect e x.property z.property⟩).mpr (shuffle_left e hx z.property))

theorem cross_cl (e : p+q=d) (x : Cycle G p) (y : Cycle H q) :
    cross e (cl p x) (cl q y) =
      cl d ⟨shuffle d (rect x.val y.val),shuffle_rect e x.property y.property⟩ := rfl

theorem cross_fwd [Group I] [Group J] (e : p+q=d) (f : G →* I) (g : H →* J)
    (x : Hom G p) (y : Hom H q) :
    fwd d (f.prodMap g) (cross e x y) = cross e (fwd p f x) (fwd q g y) := by
  obtain ⟨a,rfl⟩ := cl_surj p x
  obtain ⟨b,rfl⟩ := cl_surj q y
  rw [fwd_cl,fwd_cl,cross_cl,cross_cl,fwd_cl]
  apply congrArg (cl d)
  apply Subtype.ext
  change push (f.prodMap g) (N (back d (rect a.val b.val))) =
    N (back d (rect (push f a.val) (push g b.val)))
  rw [← N_push]
  change N (send (Prod.map (⇑f) (⇑g)) (back d (rect a.val b.val))) =
    N (back d (rect (send (⇑f) a.val) (send (⇑g) b.val)))
  rw [← back_along,along,box_rect]

#print axioms shuffle_cycle
#print axioms shuffle_rect
#print axioms shuffle_left
#print axioms shuffle_right
#print axioms cross_cl
#print axioms cross_fwd

end WeightProof.Grid
