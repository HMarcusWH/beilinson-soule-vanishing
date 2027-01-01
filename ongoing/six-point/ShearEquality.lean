import ShearDescent
import GridPower

/-! Forgetting an abelian shear in all positive rational degrees. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Shear

open WeightProof.Modular WeightProof.Anchor

variable {G H : Type} [Group G] [Group H] {d : ℕ} {K : Subgroup H} {x : Chain H}

variable {f g : G →* H}

theorem movable_boundary (norm : Normalizes f K) (diff : ∀ a, (f a)⁻¹ * g a ∈ K)
    (h : Movable f K d) {z : Chain G} (hz : z ∈ Cycle _ d) :
    push f z - push g z ∈ Boundary H d := by
  have hd := graded_le hz.1
  cases d with
  | zero =>
    obtain ⟨p,_,hm,hb⟩ := start_solution norm diff
    have hh := killed (hb _ hd)
    rw [map_sub,LinearMap.sub_apply,map_sub,N_push,N_push,N_eq hz.1,sub_eq_zero] at hh
    exact ⟨_,N_graded (hm _ hd),by rw [bd_N,bd_eq];exact hh.symm⟩
  | succ d =>
    obtain ⟨e,p,hp⟩ := progress norm diff (d := d) (fun i hi h' => h i hi (by omega))
    obtain ⟨T,ht⟩ := h (d+1) (Nat.succ_pos d) le_rfl
    obtain ⟨q,hq,he⟩ := next_progress norm hp ht
    have hh := killed (he _ hd)
    have desc := through_N p (fun a => ⟨f a,hp.equiv a⟩) (raw z)
    have hb : N (raw z) = 0 := by rw [← bd_eq];exact hz.2
    rw [map_sub,ht.forget,map_sub,hp.forget,← desc,hb,map_zero,map_zero,sub_zero,
      LinearMap.sub_apply,map_sub,N_push,N_push,N_eq hz.1,sub_eq_zero] at hh
    exact ⟨_,N_graded (hq.order _ hd),by rw [bd_N,bd_eq];exact hh.symm⟩

theorem movable_fwd (norm : Normalizes f K) (diff : ∀ a, (f a)⁻¹ * g a ∈ K)
    (h : Movable f K d) : fwd d f = fwd d g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z,rfl⟩ := cl_surj d x
  rw [fwd_cl,fwd_cl,← sub_eq_zero,← map_sub,cl_zero]
  exact movable_boundary norm diff h z.property

theorem zero_square {A : Type} [CommGroup A] (hs : ∀ a : A, a*a = 1) (hd : 0 < d)
    {z : Chain A} (hz : z ∈ Cycle A d) : z ∈ Boundary A d := by
  have h : Grid.square A = 1 := MonoidHom.ext hs
  have he := Grid.square_scales A d z hz
  rw [h] at he
  have hh := (Boundary A d).sub_mem (Grid.push_trivial hd hz) he
  rw [sub_sub_cancel] at hh
  exact ((Boundary A d).smul_mem_iff (by positivity : (2 : ℚ)^d ≠ 0)).mp hh

/-- In characteristic two the purported dilation can be replaced by
the identity since the whole positive-degree fibre homology is zero. -/
theorem move_abelian (hk : ∀ a b : K, a*b = b*a) (t : H) (ht : ∀ a, f a * t = t * f a)
    (hd : (∀ a : K, t⁻¹ * a.val * t = (a*a).val) ∨ ∀ a : K, a*a = 1) :
    Movable f K d := by
  let : CommGroup K := { (inferInstance : Group K) with mul_comm := hk }
  intro i hi _
  rcases hd with hd|hd
  · have hn : (1 : ℚ) ≠ 2^i := ne_of_lt (one_lt_pow₀ (by decide) hi.ne')
    exact ⟨_,scalar_move (σ := Grid.square K) hd hn (Grid.square_scales K i) ht⟩
  refine ⟨_,scalar_move (t := (1:H)) (σ := MonoidHom.id K) (by intro a;simp)
    (by decide : (1:ℚ) ≠ 0) ?_ (by intro a;simp)⟩
  intro z hz
  rw [zero_smul,sub_zero,push_id]
  exact zero_square hd hi hz

theorem shear_fwd (hk : ∀ a b : K, a*b = b*a) (norm : Normalizes f K) (diff : ∀ a, (f a)⁻¹ * g a ∈ K)
    (t : H) (ht : ∀ a, f a * t = t * f a)
    (hd : (∀ a : K, t⁻¹ * a.val * t = (a*a).val) ∨ ∀ a : K, a*a = 1) (d : ℕ) :
    fwd d f = fwd d g :=
  movable_fwd norm diff (move_abelian hk t ht hd)

#print axioms movable_boundary
#print axioms movable_fwd
#print axioms zero_square
#print axioms move_abelian
#print axioms shear_fwd

end WeightProof.Shear
