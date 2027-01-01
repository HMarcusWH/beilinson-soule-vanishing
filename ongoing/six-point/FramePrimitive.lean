import FrameMarginal
import FramePadding

/-!
Primitivity descends to rank d. Only mixed bidegrees occur in
the reduced diagonal, and both are strictly smaller than d.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Grid

variable {H : Type} [Group H] {f : G →* H} {r : Chain H →ₗ[ℚ] Chain G}

theorem mixed_recover (hd : 0 < d) (hr : PartialInverse f d r)
    {x : Chain G} (hx : x ∈ Cycle G d) :
    boxMap r r (testBox d (mixed f f x)) =
      testBox d (mixed (MonoidHom.id G) (MonoidHom.id G) x) := by
  rw [test_mixed f f hd hx,test_mixed _ _ hd hx]
  refine test_induction ((boxMap r r).comp (boxMap (diffAct f) (diffAct f)))
    _ (graded_le (push_cycle (diag G) hx).1) ?_
  intro p q e u hu v hv
  rw [LinearMap.comp_apply,box_rect,box_rect,box_rect]
  by_cases hp : p = 0
  · subst p
    rw [diff_zero _ hu,diff_zero _ hu,map_zero]
    simp
  by_cases hq : q = 0
  · subst q
    rw [diff_zero _ hv,diff_zero _ hv,map_zero,map_zero,map_zero]
  have h1 : 0 < p := by omega
  have h2 : 0 < q := by omega
  rw [diff_positive _ h1 hu,diff_positive _ h1 hu,diff_positive _ h2 hv,
    diff_positive _ h2 hv,hr _ h1 (by omega) _ hu,hr _ h2 (by omega) _ hv,act_id,act_id]

theorem reflect_primitive (hd : 0 < d)
    (hi : ∀ p, 0 < p → p < d → Function.Injective (fwd p f))
    {x : Chain G} (hx : x ∈ Cycle G d) (hp : push f x ∈ Primitive H d) :
    x ∈ Primitive G d := by
  obtain ⟨r,hr⟩ := retract_below hi
  rw [primitive_iff hx,← test_iff (mixed_cycle _ _ hx),← mixed_recover hd hr hx,
    mixed_diag,test_zero ((primitive_iff hp.1).mp hp),map_zero]

open PolyRep Stable WeightProof.Integral WeightProof.Polar

variable {F : Type} [Field F]

theorem reflect_at_rank [Infinite F] (hd : 0 < d) (hn : d ≤ n) {m : ℕ} (hm : n ≤ m)
    {x : Chain (Single F n)} (hx : x ∈ Cycle _ d)
    (hp : push (SquareGL.pad F hm) x ∈ Primitive _ d) : x ∈ Primitive _ d :=
  reflect_primitive hd (fun _ hp h => pad_inj_many hp (h.trans_le hn) hm) hx hp

theorem primitive_surj [Infinite F] (hd : 0 < d) (hn : d ≤ n) :
    Function.Surjective (ι (R := F) (d := d) n) := by
  intro x
  obtain ⟨y,hy⟩ := stable_surj hd hn (includePrim F d x)
  obtain ⟨z,rfl⟩ := cl_surj d y
  have he := reduced_zero x
  rw [← hy,reduced_apply,pair_ker] at he
  obtain ⟨m,hm,hm'⟩ := he
  rw [padPair,← delta_fwd,fwd_cl] at hm'
  have hp : push (SquareGL.pad F hm) z.val ∈ Primitive _ d := by
    refine ⟨push_cycle _ z.property,?_⟩
    rw [Polar.delta,LinearMap.sub_apply,LinearMap.sub_apply,fwd_cl,fwd_cl,fwd_cl,
      ← map_sub,← map_sub,cl_zero] at hm'
    exact hm'
  let u : Primitive (Single F n) d := ⟨_,reflect_at_rank hd hn hm z.property hp⟩
  refine ⟨pcl d u,prim_injective ?_⟩
  rw [prim_apply]
  exact hy

theorem absolute_band [Infinite F] (hd : 0 < d) (x : K F d) :
    x ∈ band (Integral.psi F d) 1 d := by
  obtain ⟨y,rfl⟩ := primitive_surj hd (le_refl d) x
  exact stage_band y

#print axioms mixed_recover
#print axioms reflect_primitive
#print axioms reflect_at_rank
#print axioms primitive_surj
#print axioms absolute_band

end WeightProof.Frame
