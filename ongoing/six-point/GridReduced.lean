import GridDetect

/-!
The reduced part of a paired map. Both trivial coordinates are removed
before invoking a lower-degree induction. The factors of bidegree zero
then contribute nothing, even on unnormalized chains.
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

variable [Group I] {x : Chain G}

def diffAct (f : G →* H) : Chain G →ₗ[ℚ] Chain H := act f - act 1

def mixed (f : G →* H) (g : G →* I) : Chain G →ₗ[ℚ] Chain (H × I) :=
  push (f.prod g) - push (f.prod 1) - push ((1 : G →* H).prod g)

theorem mixed_cycle (f : G →* H) (g : G →* I) (hx : x ∈ Cycle G d) :
    mixed f g x ∈ Cycle _ d :=
  (Cycle _ d).sub_mem ((Cycle _ d).sub_mem (push_cycle _ hx) (push_cycle _ hx)) (push_cycle _ hx)

theorem push_trivial (hd : 0 < d) (hx : x ∈ Cycle G d) : push (1 : G →* H) x ∈ Boundary H d := by
  have he := DFunLike.congr_fun (fwd_one (G := G) (H := H) hd) (cl d ⟨x,hx⟩)
  rw [fwd_cl,LinearMap.zero_apply,cl_zero] at he
  exact he

theorem diff_positive (f : G →* H) (hd : 0 < d) (hx : x ∈ Cycle G d) :
    diffAct f x = act f x := by rw [diffAct,LinearMap.sub_apply,act_trivial hd hx,sub_zero]

theorem diff_zero (f : G →* H) (hx : x ∈ Cycle G 0) : diffAct f x = 0 := by
  have hh : push f x = push (1 : G →* H) x := by
    rw [expand x]
    simp only [map_sum,map_smul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have h := (Finsupp.mem_supported _ _).mp hx.1 hs
    change s.len = 0 ∧ s.head = 1 at h
    cases s with
    | tip a => rw [push_one,push_one,Slat.map,Slat.map,MonoidHom.one_apply,
        show a = 1 from h.2,map_one]
    | add a t => simp [len] at h
  simp only [diffAct,act,LinearMap.sub_apply,LinearMap.comp_apply,hh,sub_self]

theorem mixed_diag (f : G →* H) (x : Chain G) :
    mixed f f x = mixed (MonoidHom.id H) (MonoidHom.id H) (push f x) := by
  simp only [mixed,LinearMap.sub_apply,push_push]
  rfl

theorem primitive_iff (hx : x ∈ Cycle G d) :
    x ∈ Primitive G d ↔ mixed (MonoidHom.id G) (MonoidHom.id G) x ∈ Boundary _ d :=
  ⟨fun h => h.2, fun h => ⟨hx,h⟩⟩

theorem product_pair (f : G →* H) (g : G →* I) (hx : x ∈ Cycle G d) :
    testBox d (push (f.prod g) x) =
      boxMap (act f) (act g) (testBox d (push (diag G) x)) := by
  rw [← test_push _ _ (push_cycle (diag G) hx),push_push]
  rfl

private theorem product_diff (f : G →* H) (g : G →* I) (z : Box G G) :
    boxMap (diffAct f) (diffAct g) z =
    boxMap (act f) (act g) z - boxMap (act f) (act (1 : G →* I)) z -
      boxMap (act (1 : G →* H)) (act g) z +
        boxMap (act (1 : G →* H)) (act (1 : G →* I)) z := by
  rw [split_box z]
  simp only [map_sum,map_smul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← smul_sub,
    ← smul_add]
  refine Finset.sum_congr rfl fun a _ => congrArg (z a • ·) ?_
  simp only [diffAct,box_cell,LinearMap.sub_apply,map_sub]
  abel

theorem test_mixed (f : G →* H) (g : G →* I) (hd : 0 < d) (hx : x ∈ Cycle G d) :
    testBox d (mixed f g x) =
      boxMap (diffAct f) (diffAct g) (testBox d (push (diag G) x)) := by
  have h : testBox d (push ((1 : G →* H).prod (1 : G →* I)) x) = 0 :=
    test_zero (push_trivial hd hx)
  rw [product_diff,← product_pair _ _ hx,← product_pair _ _ hx,← product_pair _ _ hx,
    ← product_pair _ _ hx,h,add_zero]
  simp only [mixed,LinearMap.sub_apply,map_sub]

theorem mixed_push (f : G →* H) (g : G →* I) (h : G →* G) (x : Chain G) :
    mixed f g (push h x) = mixed (f.comp h) (g.comp h) x := by
  simp only [mixed,LinearMap.sub_apply,push_push]
  rfl

#print axioms mixed_cycle
#print axioms push_trivial
#print axioms diff_positive
#print axioms diff_zero
#print axioms mixed_diag
#print axioms primitive_iff
#print axioms product_pair
#print axioms test_mixed
#print axioms mixed_push

end WeightProof.Grid
