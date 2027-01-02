import GridPower

/-!
Inversion on an abelian group acts by the degree sign. Only degree one and the reduced diagonal are needed.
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

def Reverses (σ : G →* G) (d : ℕ) : Prop :=
  ∀ x ∈ Cycle G d, push σ x - (-1 : ℚ)^d • x ∈ Boundary G d

def invert (A : Type) [CommGroup A] : A →* A := (MonoidHom.id A)⁻¹

theorem reverse_act {σ : G →* G} (hs : Reverses σ d) (f : G →* H) {x : Chain G}
    (hx : x ∈ Cycle G d) :
    act (f.comp σ) x = (-1 : ℚ)^d • act f x := by
  have he := project_boundary (push_boundary f (hs x hx))
  rw [map_sub,map_smul,push_push,map_sub,map_smul,sub_eq_zero] at he
  exact he

theorem reverse_diff {σ : G →* G} (hs : Reverses σ d) (f : G →* H) {x : Chain G}
    (hx : x ∈ Cycle G d) :
    diffAct (f.comp σ) x = (-1 : ℚ)^d • diffAct f x := by
  by_cases h : d = 0
  · subst d
    rw [diff_zero _ hx,diff_zero _ hx,smul_zero]
  have h' : 0 < d := by omega
  rw [diff_positive _ h' hx,diff_positive _ h' hx,reverse_act hs _ hx]

theorem reduced_sign {σ : G →* G} (ih : ∀ i < d, Reverses σ i) {x : Chain G}
    (hx : x ∈ Cycle G d) (hd : 0 < d) :
    testBox d (mixed σ σ x) =
    (-1 : ℚ)^d • testBox d (mixed (MonoidHom.id G) (MonoidHom.id G) x) := by
  rw [test_mixed _ _ hd hx,test_mixed _ _ hd hx]
  let e := diffAct (MonoidHom.id G)
  refine test_induction _ ((-1 : ℚ)^d • boxMap e e) (graded_le (push_cycle (diag G) hx).1) ?_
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
  have h1 := reverse_diff (ih p (by omega)) (MonoidHom.id G) ha
  have h2 := reverse_diff (ih q (by omega)) (MonoidHom.id G) hb
  rw [MonoidHom.id_comp] at h1 h2
  rw [h1,h2,map_smul,map_smul,LinearMap.smul_apply,smul_smul,← pow_add,add_comm q p,hp]

theorem reverse_zero (σ : G →* G) : Reverses σ 0 := by
  intro x hx
  have he := diff_zero σ hx
  have he' := diff_zero (MonoidHom.id G) hx
  simp only [diffAct,LinearMap.sub_apply,sub_eq_zero] at he he'
  have h := (Boundary _ _).sub_mem (cycle_project (push_cycle σ hx)) (cycle_project hx)
  rw [pow_zero,one_smul]
  change push σ x - act σ x - (x - project x) ∈ _ at h
  rwa [he,← he',act_id,sub_sub_sub_cancel_right] at h

theorem reverse_one (A : Type) [CommGroup A] : Reverses (invert A) 1 := by
  intro x hx
  let t : Prim A 1 := ⟨cl 1 ⟨x,hx⟩,(prim_cl _).mpr (degree_one hx)⟩
  have h := prim_mul (invert A) (MonoidHom.id A) t
  have hh : invert A * MonoidHom.id A = 1 := inv_mul_cancel _
  rw [hh,pfwd_id] at h
  have he : fwd 1 (1 : A →* A) (cl 1 ⟨x,hx⟩) =
      fwd 1 (invert A) (cl 1 ⟨x,hx⟩) + cl 1 ⟨x,hx⟩ := congrArg Subtype.val h
  rw [fwd_one (by decide),LinearMap.zero_apply,fwd_cl,← map_add,eq_comm,cl_zero] at he
  rw [pow_one,neg_smul,one_smul,sub_neg_eq_add]
  exact he

theorem invert_sign (A : Type) [CommGroup A] (d : ℕ) : Reverses (invert A) d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h0 : d = 0
    · subst d
      exact reverse_zero _
    by_cases h1 : d = 1
    · subst d
      exact reverse_one A
    intro x hx
    let y := push (invert A) x - (-1 : ℚ)^d • x
    have hy : y ∈ Cycle A d := (Cycle A d).sub_mem (push_cycle _ hx) ((Cycle A d).smul_mem _ hx)
    have hp : y ∈ Primitive A d := by
      apply (primitive_iff hy).mpr
      apply (test_iff (mixed_cycle _ _ hy)).mp
      unfold y
      rw [map_sub,map_smul,map_sub,map_smul,mixed_push,MonoidHom.id_comp,
        reduced_sign ih hx (by omega),sub_self]
    have hn := abelian_zero (by omega : 2 ≤ d) (⟨cl d ⟨y,hy⟩,(prim_cl _).mpr hp⟩ : Prim A d)
    exact (cl_zero d ⟨y,hy⟩).mp (congrArg Subtype.val hn)

#print axioms reverse_act
#print axioms reverse_diff
#print axioms reduced_sign
#print axioms reverse_zero
#print axioms reverse_one
#print axioms invert_sign

end WeightProof.Grid
