module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat.Homology

/-!
A finite-support proof for infinite cyclic groups. The argument works
in the homogeneous bar model used to define stable primitive classes.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof

variable {G : Type} [Group G] {d : ℕ}

def shift (a : G) : Chain G →ₗ[ℚ] Chain G := send (· * a)

theorem shift_mul (a b : G) (z : Chain G) :
    shift (a*b) z = shift b (shift a z) := by
  unfold shift
  rw [send_send]
  congr 2
  funext g
  exact (mul_assoc g a b).symm

theorem shift_one (z : Chain G) : shift 1 z = z := by
  unfold shift
  rw [show (fun g : G => g * 1) = id by funext g; exact mul_one g, send_id]

omit [Group G] in
theorem eps_zero (hd : 0 < d) {x : Chain G} (hx : x ∈ Degree G d) :
    ε x = 0 := by
  change ε x ∈ (⊥ : Submodule ℚ ℚ)
  refine by_support _ hx fun s (hs : s.len = d) => ?_
  rw [ε_one, aug_eq, hs, _root_.ite_eq_right hd.ne', Int.cast_zero]
  exact zero_mem _

omit [Group G] in
theorem raw_fills {v : G} (hd : 0 < d) {x : Chain G} (hx : x ∈ Degree G d) (hz : raw x = 0) :
    raw (cone v x) = x := by
  rw [raw_cone, hz, map_zero, eps_zero hd hx, zero_smul, sub_zero, sub_zero]

/-- Every translate difference is a finite sum of differences by the generator. -/
theorem telescope (t : G) {x : Chain G} (hx : x ∈ Degree G d) (i : ℤ) :
    shift (t^i) x - x ∈ (Degree G d).map (shift t - LinearMap.id) := by
  let U := (Degree G d).map (shift t - LinearMap.id)
  have step (a : G) : shift (a*t) x - shift a x ∈ U := by
    refine ⟨shift a x, send_degree _ hx, ?_⟩
    rw [shift_mul]
    rfl
  induction i using Int.induction_on with
  | zero =>
    rw [zpow_zero, shift_one, sub_self]
    exact U.zero_mem
  | succ i ih =>
    rw [zpow_add, zpow_one]
    simpa only [sub_add_sub_cancel] using U.add_mem (step (t^(i:ℤ))) ih
  | pred i ih =>
    have h := step (t^(-(i:ℤ)-1))
    rw [← zpow_add_one, sub_add_cancel] at h
    simpa only [sub_sub_sub_cancel_left] using U.sub_mem ih h

/-- Kernel of normalization in each homogeneous degree, for a cyclic group. -/
theorem telescope_kernel {t : G} (gen : ∀ a : G, ∃ i : ℤ, t^i = a)
    {x : Chain G} (hx : x ∈ Degree G d) (hN : N x = 0) :
    ∃ w ∈ Degree G d, shift t w - w = x := by
  have main : (LinearMap.id - N : Chain G →ₗ[ℚ] Chain G) x ∈
      (Degree G d).map (shift t - LinearMap.id) := by
    refine by_support _ hx fun s (hs : s.len = d) => ?_
    have hsc : one s.core ∈ Degree G d :=
      Finsupp.single_mem_supported _ _ (s.len_core.trans hs)
    obtain ⟨i, hi⟩ := gen s.head
    have H := telescope t hsc i
    rw [hi] at H
    unfold shift at H
    rw [send_one] at H
    change one (s.core.tag s.head) - one s.core ∈ _ at H
    rw [tag_core] at H
    rwa [LinearMap.sub_apply, LinearMap.id_apply, N_one]
  rw [LinearMap.sub_apply, LinearMap.id_apply, hN, sub_zero] at main
  exact main

/-- No nonzero finite chain is invariant under an infinite-order translation. -/
theorem invariant_zero {t : G} (hinj : Function.Injective (fun i : ℕ => t^i))
    {z : Chain G} (hinv : shift t z = z) : z = 0 := by
  have inv (i : ℕ) : shift (t^i) z = z := by
    induction i with
    | zero => rw [pow_zero, shift_one]
    | succ i ih => rw [pow_succ, shift_mul, ih, hinv]
  ext s
  change z s = 0
  by_contra h
  have mem (i : ℕ) : s.tag (t^i) ∈ z.support := by
    have inj : Function.Injective (tag (t^i)) := by
      intro a b e
      simpa only [tag_tag, mul_inv_cancel, tag_one] using congrArg (tag (t^i)⁻¹) e
    have e : shift (t^i) z (s.tag (t^i)) = z s :=
      Finsupp.mapDomain_apply_of_injective inj z s
    rw [inv] at e
    exact Finsupp.mem_support_iff.mpr (by rw [e]; exact h)
  let f : ℕ → ↥z.support := fun i => ⟨_, mem i⟩
  apply (Infinite.not_finite (α := ℕ))
  apply Finite.of_injective f
  intro i j e
  have htag : s.tag (t^i) = s.tag (t^j) := congrArg Subtype.val e
  have hh := congrArg head htag
  rw [head_tag, head_tag] at hh
  exact hinj (mul_left_cancel hh)

/-- Straighten a cycle modulo translates to a raw cycle one degree above
the possible nonzero homology of an infinite cyclic group. -/
theorem cyclic_boundary {t : G} (gen : ∀ a : G, ∃ i : ℤ, t^i = a)
    (hinj : Function.Injective (fun i : ℕ => t^i)) (hd : 2 ≤ d)
    {z : Chain G} (hz : z ∈ Cycle G d) : z ∈ Boundary G d := by
  have hz' := graded_le hz.1
  have hzN : N (raw z) = 0 := by rw [← bd_eq]; exact hz.2
  obtain ⟨w, hw, he⟩ := telescope_kernel gen (raw_degree hz') hzN
  have hwr : raw w = 0 := by
    apply invariant_zero hinj
    have e := congrArg raw he
    rw [map_sub, shift, raw_send, raw_raw, sub_eq_zero] at e
    exact e
  let v := cone (1:G) w
  have hd' : d - 1 + 1 = d := by omega
  have hv : v ∈ Degree G d := by simpa only [hd'] using cone_degree 1 hw
  have hvb : raw v = w := raw_fills (by omega) hw hwr
  let u := z - (shift t v - v)
  have hu : u ∈ Degree G d :=
    (Degree G d).sub_mem hz' ((Degree G d).sub_mem (send_degree _ hv) hv)
  have hub : raw u = 0 := by
    unfold u
    rw [map_sub, map_sub, shift, raw_send, hvb]
    exact sub_eq_zero.mpr he.symm
  refine ⟨_, N_graded (cone_degree 1 hu), ?_⟩
  rw [bd_N, bd_eq, raw_fills (by omega) hu hub]
  unfold u
  rw [map_sub, map_sub, shift, N_send, sub_self, sub_zero, N_eq hz.1]

theorem cyclic_prim {t : G} (gen : ∀ a : G, ∃ i : ℤ, t^i = a)
    (hinj : Function.Injective (fun i : ℕ => t^i)) (hd : 2 ≤ d)
    (x : Prim G d) : x = 0 := by
  obtain ⟨z, rfl⟩ := pcl_surj d x
  exact (pcl_zero d z).mpr (cyclic_boundary gen hinj hd z.prop.1)

end WeightProof
