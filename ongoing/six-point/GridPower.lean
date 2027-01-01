import GridReduced
import WeightProof.Abelian

/-!
Squaring on an abelian group acts on rational degree d by two to the d.
In degrees at least two the induction first makes the difference
primitive, using both slots of the reduced diagonal.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace WeightProof.Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {A : Type} [CommGroup A]

def Scales (σ : G →* G) (d : ℕ) : Prop :=
  ∀ x ∈ Cycle G d, push σ x - (2 : ℚ)^d • x ∈ Boundary G d

def square (A : Type) [CommGroup A] : A →* A := (MonoidHom.id A) * (MonoidHom.id A)

theorem scales_act {σ : G →* G} (hs : Scales σ d) (f : G →* H) {x : Chain G}
    (hx : x ∈ Cycle G d) :
    act (f.comp σ) x = (2 : ℚ)^d • act f x := by
  have he := project_boundary (push_boundary f (hs x hx))
  rw [map_sub,map_smul,push_push,map_sub,map_smul,sub_eq_zero] at he
  exact he

theorem scales_diff {σ : G →* G} (hs : Scales σ d) (f : G →* H) {x : Chain G}
    (hx : x ∈ Cycle G d) :
    diffAct (f.comp σ) x = (2 : ℚ)^d • diffAct f x := by
  by_cases h : d = 0
  · subst d
    rw [diff_zero _ hx,diff_zero _ hx,smul_zero]
  have h' : 0 < d := by omega
  rw [diff_positive _ h' hx,diff_positive _ h' hx,scales_act hs _ hx]

theorem reduced_scale {σ : G →* G} (ih : ∀ i < d, Scales σ i) {x : Chain G}
    (hx : x ∈ Cycle G d) (hd : 0 < d) :
    testBox d (mixed σ σ x) =
    (2 : ℚ)^d • testBox d (mixed (MonoidHom.id G) (MonoidHom.id G) x) := by
  rw [test_mixed _ _ hd hx,test_mixed _ _ hd hx]
  let e := diffAct (MonoidHom.id G)
  refine test_induction _ ((2 : ℚ)^d • boxMap e e) (graded_le (push_cycle (diag G) hx).1) ?_
  intro p q hp a ha b hb
  rw [LinearMap.smul_apply,box_rect,box_rect]
  unfold e
  by_cases hp' : p = 0
  · subst p
    rw [diff_zero _ ha,diff_zero _ ha]
    simp
  by_cases hq' : q = 0
  · subst q
    rw [diff_zero _ hb,diff_zero _ hb]
    simp
  have h1 := scales_diff (ih p (by omega)) (MonoidHom.id G) ha
  have h2 := scales_diff (ih q (by omega)) (MonoidHom.id G) hb
  rw [MonoidHom.id_comp] at h1 h2
  rw [h1,h2,map_smul,map_smul,LinearMap.smul_apply,smul_smul,← pow_add,add_comm q p,hp]

theorem scales_zero (σ : G →* G) : Scales σ 0 := by
  intro x hx
  have he := diff_zero σ hx
  have he' := diff_zero (MonoidHom.id G) hx
  simp only [diffAct,LinearMap.sub_apply,sub_eq_zero] at he he'
  have h := (Boundary _ _).sub_mem (cycle_project (push_cycle σ hx)) (cycle_project hx)
  rw [pow_zero,one_smul]
  change push σ x - act σ x - (x - project x) ∈ _ at h
  rwa [he,← he',act_id,sub_sub_sub_cancel_right] at h

theorem degree_one {x : Chain G} (hx : x ∈ Cycle G 1) : x ∈ Primitive G 1 := by
  apply (primitive_iff hx).mpr
  apply (test_iff (mixed_cycle _ _ hx)).mp
  rw [test_mixed _ _ (by decide) hx]
  refine test_induction _ (0 : Box G G →ₗ[ℚ] Box G G) (graded_le (push_cycle (diag G) hx).1) ?_
  intro p q hp a ha b hb
  rw [box_rect,LinearMap.zero_apply]
  by_cases h : p = 0
  · subst p
    rw [diff_zero _ ha,map_zero,LinearMap.zero_apply]
  have : q = 0 := by omega
  subst q
  rw [diff_zero _ hb,map_zero]

theorem scales_one (A : Type) [CommGroup A] : Scales (square A) 1 := by
  intro x hx
  let t : Prim A 1 := ⟨cl 1 ⟨x,hx⟩,(prim_cl _).mpr (degree_one hx)⟩
  have h := prim_mul (MonoidHom.id A) (MonoidHom.id A) t
  rw [pfwd_id] at h
  have he : fwd 1 (square A) (cl 1 ⟨x,hx⟩) = cl 1 ⟨x,hx⟩ + cl 1 ⟨x,hx⟩ :=
    congrArg Subtype.val h
  rw [fwd_cl,← map_add,← sub_eq_zero,← map_sub,cl_zero] at he
  rw [pow_one,two_smul]
  exact he

theorem square_scales (A : Type) [CommGroup A] (d : ℕ) : Scales (square A) d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h0 : d = 0
    · subst d
      exact scales_zero _
    by_cases h1 : d = 1
    · subst d
      exact scales_one A
    intro x hx
    let y := push (square A) x - (2 : ℚ)^d • x
    have hy : y ∈ Cycle A d := (Cycle A d).sub_mem (push_cycle _ hx) ((Cycle A d).smul_mem _ hx)
    have hp : y ∈ Primitive A d := by
      apply (primitive_iff hy).mpr
      apply (test_iff (mixed_cycle _ _ hy)).mp
      unfold y
      rw [map_sub,map_smul,map_sub,map_smul,mixed_push,MonoidHom.id_comp,
        reduced_scale ih hx (by omega),sub_self]
    have hn := abelian_zero (by omega : 2 ≤ d) (⟨cl d ⟨y,hy⟩,(prim_cl _).mpr hp⟩ : Prim A d)
    exact (cl_zero d ⟨y,hy⟩).mp (congrArg Subtype.val hn)

#print axioms scales_act
#print axioms scales_diff
#print axioms reduced_scale
#print axioms scales_zero
#print axioms degree_one
#print axioms scales_one
#print axioms square_scales

end WeightProof.Grid
