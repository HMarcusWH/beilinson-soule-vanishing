module

public import BeilinsonSoule.BarPalette

/-!
One finite set of primitive words works simultaneously for every rational
cycle supported on a prescribed small family of words. No finiteness
or torsion assumptions on the group occur in the statement.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar

open Finset

variable {G : Type*} [Group G] {N L : ℕ}

def Solves (N : ℕ) (z h : Chain G) := Len (N+1) h ∧ norm (d h) = norm z

def Common (N : ℕ) (t A : Finset (List G)) :=
  ∀ z : Chain G, z.support ⊆ t → Cycle N z → ∃ h, h.support ⊆ A ∧ Solves N z h

theorem common_of_map {t : Finset (List G)} (K : Chain G →ₗ[ℚ] Chain G)
    (ok : ∀ z : Chain G, z.support ⊆ t → Cycle N z → Solves N z (K z)) :
    ∃ A, Common N t A := by
  classical
  let A := t.biUnion (fun w => (K (b w)).support)
  refine ⟨A, fun z sub cy => ⟨K z, ?_, ok z sub cy⟩⟩
  have h : Over (fun w => w ∈ t) z := fun _ h => sub h
  have q : Over (fun w => w ∈ A) (K z) := by
    refine h.bind K ?_
    intro w hw v hv
    exact mem_biUnion.mpr ⟨w, hw, hv⟩
  exact fun _ hx => q _ hx

def cone (t : Finset G) : Chain G →ₗ[ℚ] Chain G := av t head

omit [Group G] in
theorem cone_apply (t : Finset G) (z : Chain G) : cone t z = av t (fun x => head x z) := by
  simp [cone, av, LinearMap.sum_apply]

omit [Group G] in
theorem cone_d {t : Finset G} (ne : t.Nonempty) (z : Chain G) :
    d (cone t z) = z - cone t (d z) := by
  rw [cone_apply, av_map, cone_apply]
  simp only [d_head]
  rw [av_sub, av_const ne]

theorem cone_trans {t : Finset G} (all : ∀ g, g ∈ t) (g : G) (z : Chain G) :
    cone t (trans g z) = trans g (cone t z) := by
  classical
  rw [cone_apply, cone_apply, av_map]
  have e : ∀ x ∈ t, g*x ∈ t := fun _ _ => all _
  rw [← av_permute e (fun _ _ _ _ q => mul_left_cancel q) (fun x => head x (trans g z))]
  exact av_congr (fun _ _ => (push_head _ _ _).symm)

theorem cone_norm {t : Finset G} (all : ∀ g, g ∈ t) (z : Chain G) :
    norm (cone t z) = norm (cone t (norm z)) := by
  refine on_words (norm.comp (cone t)) ((norm.comp (cone t)).comp norm) ?_ z
  intro w
  simp only [LinearMap.comp_apply, norm_b]
  split
  · next deg =>
    rw [map_zero, map_zero]
    apply norm_deg
    rw [cone_apply]
    exact (over_sum (fun x _ => deg_head (over_b deg) x)).scale _
  · cases w with
    | nil => rfl
    | cons x v =>
      rw [canon, ← trans_b, cone_trans all, norm_trans]

theorem finite_common (N : ℕ) (t : Finset (List G)) (U : Finset G) (all : ∀ g, g ∈ U) :
    ∃ A, Common N t A := by
  refine common_of_map (cone U) ?_
  intro z _ h
  constructor
  · rw [cone_apply]
    exact av_len (fun x _ => head_len x h.1)
  · rw [cone_d ⟨1,all 1⟩, map_sub, cone_norm all (d z), h.2, map_zero, map_zero, sub_zero]

omit [Group G] in
theorem pad {t : Finset G} (inf : ∀ U : Finset G, ∃ g, g ∉ U) (le : t.card ≤ N) :
    ∃ A : Finset G, t ⊆ A ∧ A.card = N := by
  classical
  induction le with
  | refl => exact ⟨t,Subset.rfl,rfl⟩
  | step _ ih =>
    obtain ⟨A, sub, size⟩ := ih
    obtain ⟨g, ng⟩ := inf A
    exact ⟨insert g A, sub.trans (subset_insert _ _), by rw [card_insert_of_notMem ng, size]⟩

/-- A common set of primitive words. N is one plus the bar degree. -/
theorem common (t : Finset (List G)) (p : 0 < L)
    (len : ∀ w ∈ t, w.length = N) (small : t.card < 2 ^ L) (sizeN : 96*L^4 ≤ N) :
    ∃ A, Common N t A := by
  classical
  by_cases fin : ∃ U : Finset G, ∀ g, g ∈ U
  · obtain ⟨U,all⟩ := fin
    exact finite_common N t U all
  have inf : ∀ U : Finset G, ∃ g, g ∉ U := fun U => Classical.not_forall.mp
    (fun h => fin ⟨U,h⟩)
  have ex : ∀ w : List G, ∃ A : Finset G, A.card = N ∧ (w ∈ t → w.toFinset ⊆ A) := by
    intro w
    by_cases hw : w ∈ t
    · obtain ⟨A,sub,size⟩ := pad inf ((List.toFinset_card_le w).trans_eq (len w hw))
      exact ⟨A,size,fun _ => sub⟩
    · obtain ⟨A,_,size⟩ := pad (t := ∅) inf (show (∅ : Finset G).card ≤ N by simp)
      exact ⟨A,size,fun h => (hw h).elim⟩
  let T := fun w => (ex w).choose
  let M := N-1-2*L
  have pl : L ≤ L^4 := by
    have := Nat.pow_le_pow_right p (show 1 ≤ 4 by decide)
    simpa using this
  have cut : M+1+2*L = N := by unfold M; omega
  have amount : 6*((2*L-1)*(2*L))^2 ≤ N := by
    have e : 6*(2*L*(2*L))^2 = 96*L^4 := by ring
    apply le_trans _ (e.le.trans sizeN)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
  have hc : ∀ w, (T w).card = N := fun w => (ex w).choose_spec.1
  obtain ⟨P⟩ := make_frames p (by omega : 0 < 2*L) cut hc small amount
  let cols := List.range (M+L)
  refine common_of_map (extend (P.colors.hom cols N)) ?_
  intro z sub cy
  have allow : Over (P.colors.Allowed cols) z := by
    intro w hw
    apply P.allow (sub hw) 1
    rw [Overlap.one_move]
    exact (ex w).choose_spec.2 (sub hw)
  have short : P.colors.slots cols < N := by
    unfold cols
    rw [P.capacity]
    omega
  exact P.colors.solves_hom cols P.natural cy allow short

/-- Uniform in the group. Repetitions and arbitrary rational coefficients are allowed. -/
theorem sparse {z : Chain G} (cy : Cycle N z) (p : 0 < L)
    (small : z.support.card < 2 ^ L) (sizeN : 96*L^4 ≤ N) : Bounds N z := by
  obtain ⟨A, fill⟩ := common z.support p cy.1 small sizeN
  obtain ⟨h,_,ok⟩ := fill z Subset.rfl cy
  exact ⟨h,ok⟩

end BeilinsonSoule.Bar
