import GridPower

/-!
Squaring in the first factor preserves the reduced-diagonal relation
after a homomorphism, even if the original cycle is not primitive.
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

variable {x : Chain G} {σ : G →* G} {f : G →* H}

theorem diff_degree (f : G →* H) {x : Chain G} (hx : x ∈ Degree G d) :
    diffAct f x ∈ Degree H d :=
  (Degree ..).sub_mem (project_degree (send_degree _ hx)) (project_degree (send_degree _ hx))

theorem test_twist (hs : ∀ i, Scales σ i) (f : G →* H) (hd : 0 < d) (hx : x ∈ Cycle G d) :
    testBox d (mixed (f.comp σ) f x) =
      boxMap (dilate 2) LinearMap.id (testBox d (mixed f f x)) := by
  rw [test_mixed _ _ hd hx,test_mixed _ _ hd hx]
  refine test_induction _ ((boxMap (dilate 2) LinearMap.id).comp
    (boxMap (diffAct f) (diffAct f))) (graded_le (push_cycle (diag G) hx).1) ?_
  intro p q _ a ha b _
  rw [LinearMap.comp_apply,box_rect,box_rect,box_rect,LinearMap.id_apply,
    scales_diff (hs p) f ha,dilate_apply _ (diff_degree _ (graded_le ha.1))]

theorem twist (hs : ∀ i, Scales σ i) (hd : 0 < d) (hx : x ∈ Cycle G d)
    (hp : push f x ∈ Primitive H d) : mixed (f.comp σ) f x ∈ Boundary _ d := by
  have hh : mixed f f x ∈ Boundary _ d := by
    rw [mixed_diag]
    exact (primitive_iff (push_cycle f hx)).mp hp
  apply (test_iff (mixed_cycle _ _ hx)).mp
  rw [test_twist hs f hd hx,test_zero hh,map_zero]

theorem twisted_additivity (hs : ∀ i, Scales σ i) (hd : 0 < d) (hx : x ∈ Cycle G d)
    (hp : push f x ∈ Primitive H d) [Group I] (u : H × H →* I) :
    push (u.comp ((f.comp σ).prod f)) x -
      (2 : ℚ)^d • push (u.comp (MonoidHom.inl H H)) (push f x) -
        push (u.comp (MonoidHom.inr H H)) (push f x) ∈ Boundary I d := by
  have hh := push_boundary u (twist hs hd hx hp)
  have he := push_boundary (u.comp (MonoidHom.inl H H)) (push_boundary f (hs d x hx))
  simp only [mixed,LinearMap.sub_apply,map_sub,push_push] at hh
  simp only [map_sub,map_smul] at he
  let l := u.comp (MonoidHom.inl H H)
  let r := u.comp (MonoidHom.inr H H)
  change push (u.comp ((f.comp σ).prod f)) x - push ((l.comp f).comp σ) x -
    push (r.comp f) x ∈ Boundary I d at hh
  rw [← push_push (l.comp f) σ,← push_push l f,← push_push r f] at hh
  change push l (push f (push σ x)) - (2 : ℚ)^d • push l (push f x) ∈ Boundary I d at he
  have ht := (Boundary _ _).add_mem hh he
  rw [show (push (u.comp ((f.comp σ).prod f)) x - push l (push f (push σ x)) -
      push r (push f x)) + (push l (push f (push σ x)) - (2 : ℚ)^d • push l (push f x)) =
    push (u.comp ((f.comp σ).prod f)) x - (2 : ℚ)^d • push l (push f x) -
      push r (push f x) by abel] at ht
  exact ht

#print axioms diff_degree
#print axioms test_twist
#print axioms twist
#print axioms twisted_additivity

end WeightProof.Grid
