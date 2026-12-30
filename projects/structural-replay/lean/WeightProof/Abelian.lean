module

public import WeightProof.FiniteStage
public import WeightProof.Cyclic

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof

/-!
On a primitive class, homomorphisms to a commutative group act
additively. Eliminate a finite set of generators one at a time,
allowing powers into the subgroup of the remaining generators.
-/

open scoped Classical

variable {G A : Type} [Group G] [CommGroup A] {d : ℕ}

theorem prim_mul (f g : G →* A) (x : Prim G d) :
    pfwd d (f*g) x = pfwd d f x + pfwd d g x := by
  let p := (f.comp (MonoidHom.fst G G)) * (g.comp (MonoidHom.snd G G))
  have L : p.comp (MonoidHom.inl G G) = f := by
    ext a
    change f a * g 1 = f a
    rw [map_one, mul_one]
  have R : p.comp (MonoidHom.inr G G) = g := by
    ext a
    change f 1 * g a = g a
    rw [map_one, one_mul]
  have h := pfwd_pair p x
  rwa [L, R] at h

theorem prim_one (x : Prim G d) : pfwd d (1 : G →* A) x = 0 := by
  have e := prim_mul (1 : G →* A) 1 x
  rw [one_mul] at e
  exact (add_left_cancel ((add_zero _).trans e)).symm

theorem prim_zpow (f : G →* A) (x : Prim G d) (i : ℤ) :
    pfwd d (f^i) x = (i:ℚ) • pfwd d f x := by
  induction i using Int.induction_on with
  | zero => rw [zpow_zero, prim_one, Int.cast_zero, zero_smul]
  | succ i ih =>
    rw [zpow_add, zpow_one, prim_mul, ih, Int.cast_add, Int.cast_one, add_smul, one_smul]
  | pred i ih =>
    apply add_right_cancel (b := pfwd d f x)
    rw [← prim_mul, ← zpow_add_one, sub_add_cancel, ih]
    have pm : ((- (i:ℤ) - 1:ℤ) : ℚ) + 1 = ((-(i:ℤ):ℤ):ℚ) := by
      rw [Int.cast_sub, Int.cast_one, sub_add_cancel]
    simpa only [pm, one_smul] using (add_smul (((- (i:ℤ) - 1:ℤ) : ℚ)) (1:ℚ) (pfwd d f x))

theorem split_generator {a : A} {S : Set A} {b : A}
    (hb : b ∈ Subgroup.closure (insert a S)) :
    ∃ i : ℤ, b / a^i ∈ Subgroup.closure S := by
  let U := Subgroup.closure S
  induction hb using Subgroup.closure_induction with
  | mem b hb =>
    rcases hb with rfl | h
    · exact ⟨1, by rw [zpow_one, div_self']; exact U.one_mem⟩
    · exact ⟨0, by rw [zpow_zero, div_one]; exact Subgroup.subset_closure h⟩
  | one => exact ⟨0, by rw [zpow_zero, div_one]; exact U.one_mem⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i+j, ?_⟩
    rw [zpow_add, ← div_mul_div_comm]
    exact U.mul_mem hi hj
  | inv x _ hx =>
    obtain ⟨i, hi⟩ := hx
    refine ⟨-i, ?_⟩
    rw [zpow_neg, inv_div_inv, ← inv_div]
    exact U.inv_mem hi

theorem power_inj {a : A} {U : Subgroup A}
    (free : ∀ i : ℤ, a^i ∈ U → i = 0)
    {i j : ℤ} (e : a^i / a^j ∈ U) : i = j :=
  sub_eq_zero.mp (free (i-j) (by rwa [zpow_sub, ← div_eq_mul_inv]))

theorem cyclic_factor {a : A} {U : Subgroup A}
    (free : ∀ i : ℤ, a^i ∈ U → i = 0)
    (hd : 2 ≤ d) (x : Prim G d) (g : G →* Subgroup.zpowers a) :
    pfwd d ((Subgroup.zpowers a).subtype.comp g) x = 0 := by
  let t : Subgroup.zpowers a := ⟨a, Subgroup.mem_zpowers a⟩
  have gen (b : Subgroup.zpowers a) : ∃ i : ℤ, t^i = b := by
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp b.prop
    exact ⟨i, Subtype.ext (by rw [Subgroup.coe_zpow]; exact hi)⟩
  have inj : Function.Injective (fun i : ℕ => t^i) := by
    intro i j e
    have eq : a^i = a^j := congrArg Subtype.val e
    apply Int.natCast_inj.mp
    apply power_inj free
    rw [zpow_natCast, zpow_natCast, eq, div_self']
    exact U.one_mem
  rw [← pfwd_pfwd, cyclic_prim gen inj hd (pfwd d g x), map_zero]

theorem finite_image (hd : 2 ≤ d) (x : Prim G d) (S : Finset A) (f : G →* A)
    (hf : ∀ g, f g ∈ Subgroup.closure (S : Set A)) :
    pfwd d f x = 0 := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have : f = 1 := MonoidHom.ext fun g => by
      simpa only [MonoidHom.one_apply, Finset.coe_empty, Subgroup.closure_empty, Subgroup.mem_bot] using hf g
    rw [this, prim_one]
  | @insert a S _ ih =>
    rw [Finset.coe_insert] at hf
    let U := Subgroup.closure (S : Set A)
    choose m hm using fun g => split_generator (hf g)
    change ∀ g, f g / a^(m g) ∈ U at hm
    by_cases h : ∃ i : ℤ, i ≠ 0 ∧ a^i ∈ U
    · obtain ⟨i,hi,hpow⟩ := h
      have hfi (g : G) : (f^i) g ∈ U := by
        have h1 := U.zpow_mem (hm g) i
        rw [div_zpow, ← zpow_mul, mul_comm (m g), zpow_mul] at h1
        rw [MonoidHom.zpow_apply, ← div_mul_cancel (f g ^ i) ((a ^ i) ^ m g)]
        exact U.mul_mem h1 (U.zpow_mem hpow _)
      have e := ih (f^i) hfi
      rw [prim_zpow] at e
      have hne : (i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hi
      rw [← inv_smul_smul₀ hne (pfwd d f x), e, smul_zero]
    have free (i : ℤ) (hi : a^i ∈ U) : i = 0 := by
      by_contra hn
      exact h ⟨i, hn, hi⟩
    have madd (b c : G) : m (b*c) = m b + m c := by
      have hbc := hm (b*c)
      rw [map_mul] at hbc
      have h2 := U.mul_mem (hm b) (hm c)
      rw [div_mul_div_comm, ← zpow_add] at h2
      have h3 := U.div_mem h2 hbc
      rw [div_div_div_cancel_left] at h3
      exact power_inj free h3
    have m1 : m 1 = 0 := by
      have h1 := madd 1 1
      rw [one_mul] at h1
      exact (add_left_cancel ((add_zero _).trans h1)).symm
    let v : G →* Subgroup.zpowers a :=
      { toFun := fun g => ⟨a^m g, Subgroup.mem_zpowers_iff.mpr ⟨m g, rfl⟩⟩
        map_one' := Subtype.ext (by change a ^ m 1 = 1; rw [m1, zpow_zero])
        map_mul' := fun b c => Subtype.ext (by
          change a ^ m (b*c) = a ^ m b * a ^ m c
          rw [madd, zpow_add]) }
    let w := (Subgroup.zpowers a).subtype.comp v
    have e : pfwd d (f / w) x = 0 := ih _ fun g => hm g
    calc
      pfwd d f x = pfwd d (f / w * w) x := by rw [div_mul_cancel]
      _ = 0 := by rw [prim_mul, e, zero_add]; exact cyclic_factor free hd x v

/-- Rational homology of an abelian group has no primitive part above degree one. -/
theorem abelian_zero (hd : 2 ≤ d) (x : Prim A d) : x = 0 := by
  obtain ⟨S, y, rfl⟩ := finite_stage x
  exact finite_image hd y S _ fun g => g.prop

end WeightProof
