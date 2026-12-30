module

public import WeightProof.Finite

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof.Modular

/-!
Killing the contribution of a locally finite subgroup in homogeneous
rational chains. Each lift uses one finite average and one raw cone.
No finiteness hypothesis on the source group is used.
-/

open scoped Classical

variable {H G : Type} [Group H] [Group G] {d : ℕ}

def LocallyFinite (A : Set H) : Prop :=
  ∀ S : Finset H, (↑S : Set H) ⊆ A → Finite (Subgroup.closure (↑S : Set H))

def rel (A : Set H) : Submodule ℚ (Chain H) :=
  Submodule.span ℚ {v | ∃ a ∈ A, ∃ w, shift a w - w = v}

theorem difference {A : Set H} {a : H} (ha : a ∈ A) (z : Chain H) :
    shift a z - z ∈ rel A :=
  Submodule.subset_span ⟨a,ha,z,rfl⟩

theorem killed {A : Set H} {z : Chain H} (hz : z ∈ rel A) :
    N z = 0 := by
  suffices rel A ≤ LinearMap.ker N from this hz
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,_,w,rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, shift, N_send, sub_self]

theorem stable {A : Set H} {z : Chain H} (hz : z ∈ rel A)
    {t : H} (ht : ∀ a ∈ A, t⁻¹ * a * t ∈ A) :
    shift t z ∈ rel A := by
  suffices rel A ≤ (rel A).comap (shift t) from this hz
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,ha,w,rfl⟩
  change shift t (shift a w - w) ∈ rel A
  rw [map_sub]
  have h := difference (ht a ha) (shift t w)
  rw [← shift_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul] at h
  rwa [← shift_mul]

def total (U : Subgroup H) [Fintype U] : Chain H →ₗ[ℚ] Chain H :=
  ∑ a : U, shift a.val

theorem total_apply (U : Subgroup H) [Fintype U] (z : Chain H) :
    total U z = ∑ a : U, shift a.val z := LinearMap.sum_apply ..

theorem total_shift {U : Subgroup H} [Fintype U] {a : H}
    (ha : a ∈ U) (z : Chain H) :
    total U (shift a z) = total U z := by
  rw [total_apply,total_apply]
  simp only [← shift_mul]
  exact Equiv.sum_comp (Equiv.mulLeft (⟨a,ha⟩ : U)) fun t => shift t.val z

theorem total_raw (U : Subgroup H) [Fintype U] (z : Chain H) :
    raw (total U z) = total U (raw z) := by
  simp only [total_apply,map_sum,shift,raw_send]

theorem shift_aug (a : H) (z : Chain H) : ε (shift a z) = ε z := by
  rw [expand z]
  simp only [map_sum,map_smul,shift,send_one,ε_one,aug_map]

theorem total_degree {U : Subgroup H} [Fintype U] {z : Chain H}
    (hz : z ∈ Degree H d) : total U z ∈ Degree H d := by
  rw [total_apply]
  exact (Degree H d).sum_mem fun _ _ => send_degree _ hz

theorem total_difference {A : Set H} {U : Subgroup H} [Fintype U]
    (hU : (U : Set H) ⊆ A) (z : Chain H) :
    total U z - (Fintype.card U:ℚ) • z ∈ rel A := by
  have h : (∑ t : U, (shift t.val z - z)) ∈ rel A :=
    (rel A).sum_mem fun t _ => difference (hU t.prop) z
  simpa only [Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,
    total_apply,Nat.cast_smul_eq_nsmul] using h

theorem averaging {A : Subgroup H} {z : Chain H} (hz : z ∈ rel A) :
    ∃ T : Finset H, (T : Set H) ⊆ A ∧ ∀ (U : Subgroup H) [Fintype U],
      (T : Set H) ⊆ U → total U z = 0 := by
  unfold rel at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨a,ha,w,rfl⟩
    refine ⟨{a}, by simpa, fun U _ h => ?_⟩
    rw [map_sub,total_shift (show a ∈ U from h (by simp)),sub_self]
  | zero => exact ⟨∅,by simp,fun U _ _ => map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨T,ht,t⟩ := hy
    obtain ⟨S,hs,s⟩ := hz
    refine ⟨T ∪ S,by rw [Finset.coe_union]; exact Set.union_subset ht hs,fun U _ h => ?_⟩
    rw [Finset.coe_union] at h
    rw [map_add, t U (Set.Subset.trans Set.subset_union_left h),
      s U (Set.Subset.trans Set.subset_union_right h),add_zero]
  | smul a z _ hz =>
    obtain ⟨T,ht,t⟩ := hz
    exact ⟨T,ht,fun U _ h => by rw [map_smul,t U h,smul_zero]⟩

theorem solve_finite {A : Set H} {U : Subgroup H} [Fintype U] {z : Chain H}
    (hu : (U:Set H) ⊆ A) (hd : z ∈ Degree H d) (he : ε z = 0)
    (hr : raw (total U z) = 0) : ∃ v ∈ Degree H (d+1), z - raw v ∈ rel A := by
  have he' : ε (total U z) = 0 := by
    simp only [total_apply,map_sum,shift_aug,he,Finset.sum_const_zero]
  have h0 : raw (cone (1:H) (total U z)) = total U z := by
    rw [raw_cone,hr,map_zero,sub_zero,he',zero_smul,sub_zero]
  have nc : (Fintype.card U:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(Fintype.card U:ℚ)⁻¹ • cone (1:H) (total U z),
    (Degree H (d+1)).smul_mem _ (cone_degree _ (total_degree (U:=U) hd)),?_⟩
  have h := (rel A).smul_mem (Fintype.card U:ℚ)⁻¹
    ((rel A).neg_mem (total_difference (U:=U) (A:=A) hu z))
  rw [map_smul,h0]
  rw [neg_sub,smul_sub,inv_smul_smul₀ nc] at h
  exact h

theorem solve {A : Subgroup H} (hf : LocallyFinite (A:Set H)) {z : Chain H}
    (hd : z ∈ Degree H d) (he : ε z = 0) (hz : raw z ∈ rel A) :
    ∃ v ∈ Degree H (d+1), z - raw v ∈ rel A := by
  obtain ⟨T,ht,hT⟩ := averaging hz
  let U := Subgroup.closure (↑T : Set H)
  let _ : Finite U := hf T ht
  let _ := Fintype.ofFinite U
  apply solve_finite (U:=U) (A:=(A:Set H)) ((Subgroup.closure_le A).mpr ht) hd he
  rw [total_raw,hT U Subgroup.subset_closure]


/-!
Two maps differing in a locally finite subgroup have equal rational
homology maps. The subgroup only has to be normalized by the first
image. Construct corrections one degree at a time, solving before
coinvariants modulo the locally finite subgroup.
-/

open scoped Classical

variable {G H : Type} [Group G] [Group H] {d : ℕ}

def Equivariant (f : G →* H) (p : Chain G →ₗ[ℚ] Chain H) : Prop :=
  ∀ a z, p (shift a z) = shift (f a) (p z)

def extend (f : G →* H) (w : Slat G → Chain H) : Chain G →ₗ[ℚ] Chain H :=
  Finsupp.linearCombination ℚ (fun s => shift (f s.head) (w s.core))

theorem extend_one (f : G →* H) (w : Slat G → Chain H) (s : Slat G) :
    extend f w (one s) = shift (f s.head) (w s.core) := by
  rw [extend,one,Finsupp.linearCombination_single,one_smul]

theorem extend_equivariant (f : G →* H) (w : Slat G → Chain H) :
    Equivariant f (extend f w) := by
  intro a z
  rw [expand z]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : shift a (one s) = one (s.tag a) := send_one _ _
  rw [h,extend_one,extend_one,head_tag,core_tag,map_mul,shift_mul]

theorem push_shift (f : G →* H) (a : G) (z : Chain G) :
    push f (shift a z) = shift (f a) (push f z) := by
  change send f (send (· * a) z) = send (· * f a) (send f z)
  rw [send_send,send_send]
  exact congrArg (fun u => send u z) (funext fun x => map_mul f x a)

theorem push_aug (f : G →* H) (z : Chain G) : ε (push f z) = ε z := by
  rw [expand z]
  simp only [map_sum,map_smul,push_one,ε_one,aug_map]

variable {f g : G →* H} {A : Subgroup H}

def error (f g : G →* H) (p : Chain G →ₗ[ℚ] Chain H) : Chain G →ₗ[ℚ] Chain H :=
  push f - push g - p.comp raw

theorem error_shift (diff : ∀ a, (f a)⁻¹ * g a ∈ A)
    {p : Chain G →ₗ[ℚ] Chain H} (hp : Equivariant f p) (a : G) (z : Chain G) :
    error f g p (shift a z) - shift (f a) (error f g p z) ∈ rel A := by
  have hr : raw (shift a z) = shift a (raw z) := raw_send _ _
  simp only [error, LinearMap.sub_apply, LinearMap.comp_apply, hr, hp a, push_shift,map_sub]
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]
  have h := (rel (A : Set H)).neg_mem (difference (diff a) (shift (f a) (push g z)))
  rwa [neg_sub,← shift_mul,mul_inv_cancel_left] at h

structure Solved (f g : G →* H) (A : Subgroup H) (d : ℕ)
    (p q : Chain G →ₗ[ℚ] Chain H) : Prop where
  left : Equivariant f p
  right : Equivariant f q
  degree : ∀ z ∈ Degree G d, q z ∈ Degree H (d+1)
  boundary : ∀ z ∈ Degree G d, error f g p z - raw (q z) ∈ rel A

set_option maxHeartbeats 420000 in
theorem finish_degree (hf : LocallyFinite (A:Set H)) (diff : ∀ a, (f a)⁻¹ * g a ∈ A)
    (norm : ∀ a b, b ∈ A → (f a)⁻¹ * b * f a ∈ A)
    {p : Chain G →ₗ[ℚ] Chain H} (hp : Equivariant f p)
    (deg : ∀ z ∈ Degree G d, error f g p z ∈ Degree H d)
    (aug : ∀ z ∈ Degree G d, ε (error f g p z) = 0)
    (cyc : ∀ z ∈ Degree G d, raw (error f g p z) ∈ rel A) :
    ∃ q, Solved f g A d p q := by
  have lives (s : Slat G) (hs : s.len = d) : one s ∈ Degree G d :=
    Finsupp.single_mem_supported _ _ hs
  have lift (s : Slat G) : ∃ w, s.len = d →
      w ∈ Degree H (d+1) ∧ error f g p (one s) - raw w ∈ rel A := by
    by_cases h : s.len = d
    · obtain ⟨w,hw,he⟩ := solve hf (deg _ (lives s h)) (aug _ (lives s h)) (cyc _ (lives s h))
      exact ⟨w,fun _ => ⟨hw,he⟩⟩
    · exact ⟨0,fun e => False.elim (h e)⟩
  choose w hw using lift
  refine ⟨extend f w,hp,extend_equivariant _ _,?_,?_⟩
  · intro z hz
    refine by_support _ hz fun s (hs : s.len = d) => ?_
    rw [extend_one]
    exact send_degree _ (hw s.core (s.len_core.trans hs)).1
  · intro z hz
    let r : Chain G →ₗ[ℚ] Chain H := error f g p - raw.comp (extend f w)
    suffices h : r z ∈ rel A by
      simpa only [r,LinearMap.sub_apply,LinearMap.comp_apply] using h
    refine by_support r hz fun s (hs : s.len = d) => ?_
    have h := stable (hw s.core (s.len_core.trans hs)).2 (norm s.head)
    have h1 := error_shift diff hp s.head (one s.core)
    have e : shift s.head (one s.core) = one s := by
      change send (· * s.head) (one s.core) = one s
      rw [send_one,show Slat.map (· * s.head) s.core = s from tag_core s]
    rw [e] at h1
    rw [map_sub] at h
    have hh := (rel (A : Set H)).add_mem h1 h
    rw [sub_add_sub_cancel] at hh
    simp only [r,LinearMap.sub_apply,LinearMap.comp_apply]
    rw [extend_one,shift,raw_send]
    exact hh

theorem solved (hf : LocallyFinite (A:Set H)) (diff : ∀ a, (f a)⁻¹ * g a ∈ A)
    (norm : ∀ a b, b ∈ A → (f a)⁻¹ * b * f a ∈ A) (d : ℕ) :
    ∃ p q, Solved f g A d p q := by
  induction d with
  | zero =>
    refine ⟨0,finish_degree hf diff norm (by intro a z; simp) ?_ ?_ ?_⟩
    · intro z hz
      simp only [error, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, sub_zero]
      exact (Degree H 0).sub_mem (send_degree _ hz) (send_degree _ hz)
    · intro z _
      simp [error, push_aug]
    · intro z hz
      simp [error, raw_push,raw_zero hz]
  | succ d ih =>
    obtain ⟨p,q,h⟩ := ih
    refine ⟨q,finish_degree hf diff norm h.right ?_ ?_ ?_⟩
    · intro z hz
      exact (Degree H (d+1)).sub_mem
        ((Degree H (d+1)).sub_mem (send_degree f hz) (send_degree g hz))
        (h.degree _ (raw_degree hz))
    · intro z hz
      apply eps_zero (Nat.succ_pos d)
      exact (Degree H (d+1)).sub_mem
        ((Degree H (d+1)).sub_mem (send_degree f hz) (send_degree g hz))
        (h.degree _ (raw_degree hz))
    · intro z hz
      have hh := h.boundary (raw z) (raw_degree hz)
      simpa only [error, LinearMap.sub_apply,LinearMap.comp_apply,raw_raw,map_zero,sub_zero,
        map_sub,raw_push] using hh

theorem locally_finite_homology (hf : LocallyFinite (A:Set H))
    (diff : ∀ a, (f a)⁻¹ * g a ∈ A)
    (norm : ∀ a b, b ∈ A → (f a)⁻¹ * b * f a ∈ A) (d : ℕ) :
    fwd d f = fwd d g := by
  obtain ⟨p,q,h⟩ := solved hf diff norm d
  refine LinearMap.ext fun x => ?_
  obtain ⟨z,rfl⟩ := cl_surj d x
  rw [fwd_cl,fwd_cl,← sub_eq_zero,← map_sub,cl_zero]
  have hz := graded_le z.prop.1
  refine ⟨_,N_graded (h.degree _ hz),?_⟩
  have e := killed (h.boundary _ hz)
  have desc := through_N p fun a => ⟨f a,h.left a⟩
  have hb : N (raw z.val) = 0 := by rw [← bd_eq]; exact z.prop.2
  simp only [error,LinearMap.sub_apply,LinearMap.comp_apply,map_sub] at e
  rw [← desc,hb,map_zero,map_zero,sub_zero,N_push,N_push,N_eq z.prop.1] at e
  rw [bd_N,bd_eq]
  exact (sub_eq_zero.mp e).symm

end WeightProof.Modular
