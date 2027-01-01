import AnchorStraighten

/-!
Extend an equivariant correction one dimension at a time by coning on
normalized representatives and translating back. The initial correction
is allowed to be non-equivariant before precomposition by raw.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

open WeightProof.Modular

variable {G H : Type} [Group G] [Group H] {d : ℕ} {φ : G →* H}

variable {p e : Chain G →ₗ[ℚ] Chain H}

theorem correct (hd : 0 < d) (he : Straight φ d e) :
    ∃ q, Equivariant φ q ∧ (∀ x ∈ Degree G d, q x ∈ Degree H (d+1)) ∧
      ∀ x ∈ Degree G d, raw (q x) = e x := by
  let w (s : Slat G) := cone 1 (e (one s))
  have mem (s : Slat G) (hs : s.len = d) : one s.core ∈ Degree G d :=
    Finsupp.single_mem_supported _ _ (s.len_core.trans hs)
  refine ⟨extend φ w,extend_equivariant _ _,?_,?_⟩
  · intro x hx
    refine by_support _ hx fun s hs => ?_
    rw [extend_one]
    exact send_degree _ (cone_degree _ (he.degree _ (mem s hs)))
  intro x hx
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h := mem s ((Finsupp.mem_supported _ _).mp hx hs)
  have ht : shift s.head (one s.core) = one s := by
    change send (· * s.head) (one s.core) = one s
    rw [send_one,show Slat.map (· * s.head) s.core = s from tag_core s]
  rw [extend_one,shift,raw_send]
  have hw : raw (w s.core) = e (one s.core) := raw_fills hd (he.degree _ h) (he.cycle _ h)
  rw [hw]
  exact congrArg (x s • ·) ((he.equiv _ h s.head).symm.trans (congrArg e ht))

theorem next_straight (hd : 0 < d) (he : Straight φ d (push φ - p.comp raw)) :
    ∃ q, Equivariant φ q ∧ Straight φ (d+1) (push φ - q.comp raw) := by
  obtain ⟨q,hq,hm,hb⟩ := correct hd he
  refine ⟨q,hq,?_,?_,?_⟩
  · intro x hx
    exact (Degree H _).sub_mem (send_degree _ hx) (hm _ (raw_degree hx))
  · intro x hx
    rw [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,raw_push,hb _ (raw_degree hx),
      LinearMap.sub_apply,LinearMap.comp_apply,raw_raw,map_zero,sub_zero,sub_self]
  intro x _ a
  have hh : raw (shift a x) = shift a (raw x) := raw_send _ _
  rw [LinearMap.sub_apply,LinearMap.comp_apply,hh,push_shift,hq,
    LinearMap.sub_apply,LinearMap.comp_apply,map_sub]

theorem kills_above {k : ℕ} (hk : 0 < k) (hd : k < d)
    (he : Straight φ k (push φ - p.comp raw)) {x : Chain G} (hx : x ∈ Cycle G d) :
    push φ x ∈ Boundary H d := by
  have up : ∃ q, Equivariant φ q ∧ Straight φ d (push φ - q.comp raw) := by
    clear hx
    induction d,hd using Nat.le_induction with
    | base => exact next_straight hk he
    | succ n h ih =>
      obtain ⟨q,_,hq⟩ := ih
      exact next_straight (by omega) hq
  obtain ⟨q,hq,hq'⟩ := up
  obtain ⟨f,_,hm,hb⟩ := correct (by omega) hq'
  have hg := graded_le hx.1
  refine ⟨N (f x),N_graded (hm _ hg),?_⟩
  have hh := through_N q (fun a => ⟨φ a,hq a⟩) (raw x)
  have h0 : N (raw x) = 0 := by rw [← bd_eq];exact hx.2
  rw [bd_N,bd_eq,hb _ hg,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,← hh,h0,map_zero,
    map_zero,sub_zero,N_push,N_eq hx.1]

theorem path_vanishing (hd : 2 ≤ d) (p : PathsOver φ) {x : Chain G} (hx : x ∈ Cycle G d) :
    push φ x ∈ Boundary H d := kills_above (by decide) hd (start_straight p) hx

theorem free_vanishing [IsFreeGroup G] (hd : 2 ≤ d) {x : Chain G} (hx : x ∈ Cycle G d) :
    x ∈ Boundary G d := by
  have h := path_vanishing hd (free_paths (MonoidHom.id G)) hx
  rwa [push_id] at h

#print axioms correct
#print axioms next_straight
#print axioms kills_above
#print axioms path_vanishing
#print axioms free_vanishing

end WeightProof.Anchor
