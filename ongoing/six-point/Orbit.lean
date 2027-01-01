import Relay
import OddFace
import PureFace

/-!
# An exterior witness with at most one simplex

An odd-dimensional simplex boundary has coefficients of absolute
value at most one. Unless the simplex lies in the padded subgroup,
at most one face lies there. A norm comparison then forces the
simplex into that subgroup whenever the target is nonzero.

Pull back and apply the first homomorphism again. Outside the initial
support, the iterates acquire only integral coefficients. A nonzero
such coefficient cannot disappear, since every step multiplies by
a scalar of magnitude at least two and adds at most one. The support
cardinality never increases. Thus the whole orbit uses at most twice
the initial number of slots. On this finite-dimensional span the
shift minus the scalar is invertible, giving a filling at the input rank.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.Elimination SixPoint.Four Finset
open scoped Classical

namespace WeightProof.Orbit
variable {G H : Type} [Group G] [Group H] {d : ℕ}
  {L J : G →* H} {c : ℤ} {z : Chain G} {b : Chain H}

private theorem large (hc : 2 ≤ c.natAbs) : (2 : ℚ) ≤ |(c : ℚ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast hc

private theorem integral {s t : Slat H} (hn : bd (one s) t ≠ 0) :
    1 ≤ |bd (one s) t| := by
  have e : bd (one s) = ofIntegral (s.bord.mapDomain core) := by
    rw [bd_eq, raw_one, ofIntegral_mapDomain]
    rfl
  rw [e, ofIntegral_apply, Int.cast_ne_zero] at hn
  rw [e, ofIntegral_apply, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hn

omit [Group G] in
theorem scale (hc : 2 ≤ c.natAbs) (z : Chain G) :
    norm₁ ((c : ℚ) • z) = |(c : ℚ)| * norm₁ z := by
  have hn : (c : ℚ) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by decide) (large hc))
  unfold norm₁
  rw [Finsupp.support_smul_eq hn, mul_sum]
  simp only [Finsupp.smul_apply, smul_eq_mul, abs_mul]

omit [Group G] in
private theorem inj (g : G → G) (hc : 2 ≤ c.natAbs) :
    Function.Injective ⇑(send g - (c : ℚ) • LinearMap.id : Chain G →ₗ[ℚ] Chain G) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change send g x - (c : ℚ) • x = 0 at hx
  by_contra hn
  have h : |(c : ℚ)| * norm₁ x ≤ norm₁ x := by
    rw [← scale hc, ← sub_eq_zero.mp hx]
    exact norm_map (Slat.map g) x
  exact h.not_gt (lt_mul_of_one_lt_left (norm_pos hn) (lt_of_lt_of_le (by decide) (large hc)))

omit [Group G] in
private theorem slots (x : ℕ → Chain G) (hc : 2 ≤ c.natAbs)
    (size : ∀ n, (x (n+1)).support.card ≤ (x n).support.card)
    (digits : ∀ n j, let a := (x (n+1) - (c : ℚ) • x n) j
      |a| ≤ 1 ∧ (a ≠ 0 → 1 ≤ |a|)) :
    ∃ T : Finset (Slat G), T.card ≤ 2 * (x 0).support.card ∧ ∀ n, (x n).support ⊆ T := by
  let S n := (x n).support \ (x 0).support
  have growth (n : ℕ) (j : Slat G) (hj : 1 ≤ |x n j|) : 1 ≤ |x (n+1) j| := by
    have e : |(c : ℚ)| * |x n j| ≤ |x (n+1) j| + 1 := by
      calc
        _ = |x (n+1) j - (x (n+1) - (c : ℚ) • x n) j| := by
          rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, sub_sub_cancel, abs_mul]
        _ ≤ _ := (abs_sub ..).trans (add_le_add_right (digits n j).1 _)
    have h := (large hc).trans ((le_mul_of_one_le_right (abs_nonneg _) hj).trans e)
    linarith
  have gap (n : ℕ) (j : Slat G) (hj : j ∈ S n) : 1 ≤ |x n j| := by
    induction n with
    | zero => exact ((mem_sdiff.mp hj).2 (mem_sdiff.mp hj).1).elim
    | succ n ih =>
      by_cases h : j ∈ (x n).support
      · exact growth _ _ (ih (mem_sdiff.mpr ⟨h, (mem_sdiff.mp hj).2⟩))
      have e := (digits n j).2
      rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp h,
        smul_zero, sub_zero] at e
      exact e (Finsupp.mem_support_iff.mp (mem_sdiff.mp hj).1)
  have mono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro n j hj
    exact mem_sdiff.mpr ⟨Finsupp.mem_support_iff.mpr (abs_pos.mp
      (lt_of_lt_of_le zero_lt_one (growth _ _ (gap _ _ hj)))), (mem_sdiff.mp hj).2⟩
  have bound (n) : (S n).card ≤ (x 0).support.card :=
    (card_le_card sdiff_subset).trans (antitone_nat_of_succ_le (f := fun i => (x i).support.card) size (Nat.zero_le n))
  let P (k : ℕ) := ∃ i, (S i).card = k
  obtain ⟨N, hN⟩ := Nat.findGreatest_spec (P := P) (bound 0) ⟨0, rfl⟩
  have covers (n) : S n ⊆ S N := by
    rcases le_total n N with h | h
    · exact mono h
    have hle : (S n).card ≤ (S N).card := by
      rw [hN]
      exact Nat.le_findGreatest (bound n) ⟨n, rfl⟩
    exact (eq_of_subset_of_card_le (mono h) hle).symm.subset
  refine ⟨(x 0).support ∪ S N, (card_union_le ..).trans ?_, ?_⟩
  · rw [two_mul]
    exact Nat.add_le_add_left (bound N) _
  intro n j hj
  by_cases h : j ∈ (x 0).support
  · exact mem_union_left _ h
  exact mem_union_right _ (covers n (mem_sdiff.mpr ⟨hj, h⟩))

omit [Group G] in
private theorem span (x : ℕ → Chain G) (g : G → G) (hc : 2 ≤ c.natAbs)
    (step : ∀ n, x (n+1) = send g (x n))
    (T : Finset (Slat G)) (ht : ∀ n, (x n).support ⊆ T) :
    x 0 ∈ Submodule.span ℚ (Set.range fun n => x (n+1) - (c : ℚ) • x n) := by
  let Q := Submodule.span ℚ (Set.range x)
  have mem (n) : x n ∈ Q := Submodule.subset_span ⟨n, rfl⟩
  let U := Finsupp.supported ℚ ℚ (T : Set (Slat G))
  have sub : Q ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact (Finsupp.mem_supported _ _).mpr (ht n)
  let e : Q →ₗ[ℚ] T → ℚ := {
    toFun := fun v j => v.val j.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have ie : Function.Injective e := by
    intro u v h
    apply Subtype.ext
    ext j
    by_cases hj : j ∈ T
    · exact congrFun h ⟨j, hj⟩
    have out (u : Q) : u.val j = 0 := Finsupp.notMem_support_iff.mp
      (fun he => hj ((Finsupp.mem_supported _ _).mp (sub u.prop) he))
    exact (out u).trans (out v).symm
  have fin := FiniteDimensional.of_injective e ie
  let D : Chain G →ₗ[ℚ] Chain G := send g - (c : ℚ) • LinearMap.id
  have eq (n) : D (x n) = x (n+1) - (c : ℚ) • x n := by rw [step]; rfl
  have dc : Q ≤ Q.comap D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change D (x n) ∈ Q
    rw [eq]
    exact Q.sub_mem (mem _) (Q.smul_mem _ (mem _))
  let f : Q →ₗ[ℚ] Q := D.restrict (fun _ hx => dc hx)
  have hi : Function.Injective f :=
    fun _ _ h => Subtype.ext (inj g hc (congrArg Subtype.val h))
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hi ⟨x 0, mem 0⟩
  have ht' : x 0 ∈ Q.map D := ⟨u.val, u.prop, congrArg Subtype.val hu⟩
  unfold Q at ht'
  rw [Submodule.map_span, ← Set.range_comp] at ht'
  simpa only [Function.comp_def, eq] using ht'

private theorem inside (hd : 2 ≤ d) (he : Even d)
    (hj : Function.Injective J) (hc : 2 ≤ c.natAbs) (hz : z ≠ 0)
    (s : Slat H) (hs : s.len = d+1) (hh : s.head = 1)
    (eb : bd (one s) = push L z - (c : ℚ) • push J z) :
    ∀ x ∈ entries s, x ∈ J.range := by
  by_contra hn
  let T := z.support.image (Slat.map J)
  let y := bd (one s)
  have hy : y ∈ Cycle H d := boundary_le ⟨one s, Finsupp.single_mem_supported _ _
    (show s.len = d+1 ∧ s.head = 1 from ⟨hs, hh⟩), rfl⟩
  have ny : y ≠ 0 := fun h => hz (closed_zero hj hc eb h)
  have two := SmallBudget.cycle_support (by omega) he hy.1 hy.2 ny
  have ht (t : Slat H) (h : t ∈ T) : ∀ x ∈ entries t, x ∈ J.range := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp h
    rw [Diagonal.entries_map]
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact ⟨a, rfl⟩
  have few : (y.support ∩ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro t h v h'
    obtain ⟨t₁,t₂⟩ := mem_inter.mp h
    obtain ⟨v₁,v₂⟩ := mem_inter.mp h'
    exact PureFace.unique hd _ s hs hh hn _ _ t₁ v₁ (ht _ t₂) (ht _ v₂)
  have out : ∃ t ∈ y.support, t ∉ T := by
    by_contra! h
    rw [inter_eq_left.mpr h] at few
    omega
  obtain ⟨t, hty, htT⟩ := out
  have lower : 1 ≤ |push L z t| := by
    have e : push J z t = 0 := Finsupp.notMem_support_iff.mp
      (fun h => htT (Finsupp.mapDomain_support (f := Slat.map J) (s := z) h))
    have h := integral (Finsupp.mem_support_iff.mp hty)
    rwa [eb, Finsupp.sub_apply, Finsupp.smul_apply, e, smul_zero, sub_zero] at h
  have upper : (∑ u ∈ T, |y u|) ≤ 1 := by
    calc
      _ = ∑ u ∈ y.support ∩ T, |y u| := by
        symm
        refine sum_subset inter_subset_right ?_
        intro u hu h
        rw [Finsupp.notMem_support_iff.mp (fun h' => h (mem_inter.mpr ⟨h',hu⟩)), abs_zero]
      _ ≤ ∑ _u ∈ y.support ∩ T, (1 : ℚ) := sum_le_sum fun u _ => OddFace.bound he s hs u
      _ ≤ 1 := by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast few
  have ji : Function.Injective (Slat.map J) := by
    obtain ⟨r, hr⟩ := hj.exists_leftInverse
    refine Function.LeftInverse.injective (g := Slat.map r) fun v => ?_
    rw [Slat.map_map, hr.id, Slat.map_id]
  have atJ (u) : push L z u - y u = (c : ℚ) * push J z u := by
    unfold y
    rw [eb, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, sub_sub_cancel]
  have norm : |(c : ℚ)| * norm₁ z ≤ norm₁ z := by
    calc
      _ = ∑ u ∈ T, |push L z u - y u| := by
        rw [norm₁, mul_sum, show T = _ from rfl, sum_image ji.injOn]
        apply sum_congr rfl
        intro u _
        rw [atJ, abs_mul, show push J z (u.map J) = z u from
          Finsupp.mapDomain_apply_of_injective ji z u]
      _ ≤ ∑ u ∈ T, (|push L z u| + |y u|) := sum_le_sum fun _ _ => abs_sub ..
      _ ≤ ∑ u ∈ insert t T, |push L z u| := by
        rw [sum_insert htT, sum_add_distrib, add_comm]
        exact add_le_add_left (upper.trans lower) _
      _ ≤ norm₁ (push L z) := norm_restrict ..
      _ ≤ norm₁ z := norm_map (Slat.map L) z
  exact norm.not_gt (lt_mul_of_one_lt_left (norm_pos hz) (lt_of_lt_of_le (by decide) (large hc)))

theorem retract (r : H → G) (hr : Function.LeftInverse r J)
    (s : Slat H) (hs : ∀ x ∈ entries s, x ∈ J.range) :
    (s.map r).map J = s := by
  have fix (x : H) (hx : x ∈ J.range) : J (r x) = x := by
    obtain ⟨a, rfl⟩ := hx
    rw [hr a]
  induction s with
  | tip a => simp [Slat.map, fix a (hs a (by simp [entries]))]
  | add a v ih =>
    rw [Slat.map, Slat.map, fix a (hs a (by simp [entries])),
      ih (fun x hx => hs x (mem_insert_of_mem hx))]

private def admissible (d : ℕ) (L J : G →* H) (c : ℤ) (z : Chain G) : Prop :=
  ∃ s : Slat H, s.len = d+1 ∧ s.head = 1 ∧ bd (one s) = push L z - (c : ℚ) • push J z

private theorem next (hd : 2 ≤ d) (he : Even d) (r : H → G) (hr : Function.LeftInverse r J)
    (hc : 2 ≤ c.natAbs) (hz : admissible d L J c z) :
    let y := send (r ∘ L) z
    admissible d L J c y ∧
    (∃ w ∈ Graded G (d+1), w.support.card ≤ 1 ∧ bd w = y - (c : ℚ) • z) ∧
    ∀ j, let a := (y - (c : ℚ) • z) j
      |a| ≤ 1 ∧ (a ≠ 0 → 1 ≤ |a|) := by
  dsimp only
  by_cases hn : z = 0
  · subst z
    rw [map_zero, smul_zero, sub_zero]
    exact ⟨hz, ⟨0, (Graded ..).zero_mem, by simp, map_zero _⟩, by simp⟩
  obtain ⟨s, hs, hh, eb⟩ := hz
  let t := s.map r
  let y := send (r ∘ L) z
  have ts : t.map J = s := retract r hr s (inside hd he hr.injective hc hn _ hs hh eb)
  have ht : t.len = d+1 := (len_map s r).trans hs
  have h1 : t.head = 1 := by
    apply hr.injective
    rw [← head_map t J, ts, hh, map_one]
  have e : bd (one t) = y - (c : ℚ) • z := by
    have eq := congrArg (send r) eb
    rw [← ts, ← push_one, bd_push, map_sub, map_smul] at eq
    change send r (send J (bd (one t))) =
      send r (send L z) - (c : ℚ) • send r (send J z) at eq
    rwa [send_send, send_send, send_send, hr.id, send_id, send_id] at eq
  have ey : push J y = push L z := by
    have eq := congrArg (push J) e
    rw [← bd_push, push_one, ts, eb, map_sub, map_smul] at eq
    exact (sub_left_inj.mp eq).symm
  refine ⟨⟨t.map L, (len_map _ _).trans ht, by rw [head_map, h1, map_one], ?_⟩,
    ⟨one t, Finsupp.single_mem_supported _ _ (show t.len = d+1 ∧ t.head = 1 from ⟨ht,h1⟩),
      Cone.one_bound _, e⟩, ?_⟩
  · change bd (one (t.map L)) = push L y - (c : ℚ) • push J y
    rw [← push_one, bd_push, e, map_sub, map_smul, ey]
  intro j
  change |(y - (c : ℚ) • z) j| ≤ 1 ∧ _
  rw [← e]
  exact ⟨OddFace.bound he t ht j, fun h => integral h⟩

private theorem iterate (hd : 2 ≤ d) (he : Even d)
    (hj : Function.Injective J) (hc : 2 ≤ c.natAbs) (hz : admissible d L J c z) :
    Filled d (2 * z.support.card) z := by
  obtain ⟨r, hr⟩ := hj.exists_leftInverse
  let g : G → G := r ∘ L
  let x (n : ℕ) := (send g)^[n] z
  have step (n) : x (n+1) = send g (x n) := Function.iterate_succ_apply' _ _ _
  have ok (n) : admissible d L J c (x n) := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [step]
      exact (next hd he r hr hc ih).1
  have size (n) : (x (n+1)).support.card ≤ (x n).support.card := by
    rw [step]
    exact Cone.map_bound (Slat.map g) _
  have dig (n) := (next hd he r hr hc (ok n)).2.2
  obtain ⟨T, ct, ht⟩ := slots x hc size (fun n => by rw [step]; exact dig n)
  have hz' := span x g hc step T ht
  obtain ⟨D, sub, hzD⟩ := Submodule.mem_span_finite_of_mem_span hz'
  have fill (i : D) : ∃ w ∈ Graded G (d+1), w.support.card ≤ 1 ∧ bd w = i.val ∧
      (bd w).support ⊆ T := by
    obtain ⟨n, e⟩ := sub i.prop
    obtain ⟨w, hw, cw, ew⟩ := (next hd he r hr hc (ok n)).2.1
    change bd w = send g (x n) - (c : ℚ) • x n at ew
    rw [← step] at ew
    refine ⟨w, hw, cw, ew.trans e, ?_⟩
    rw [ew]
    exact Finsupp.support_sub.trans (union_subset (ht _) (Finsupp.support_smul.trans (ht _)))
  choose w hw cw ew sw using fill
  have hz'' : z ∈ Submodule.span ℚ (Set.range fun i => bd (w i)) := by
    apply Submodule.span_mono _ hzD
    intro t h
    exact ⟨⟨t, h⟩, ew ⟨t,h⟩⟩
  obtain ⟨u, hu, eu, cu⟩ := Relay.compress w 1 hw cw T sw hz''
  rw [Nat.mul_one] at cu
  exact ⟨u, hu, eu, cu.trans ct⟩

/-- A single exterior simplex suffices in every positive even degree for
any two groups. Only the second homomorphism has to be injective. -/
theorem single (hd : 2 ≤ d) (he : Even d) (hj : Function.Injective J)
    (hc : 2 ≤ c.natAbs) (hb : b ∈ Graded H (d+1))
    (eb : bd b = push L z - (c : ℚ) • push J z) (hs : b.support.card ≤ 1) :
    Filled d (2 * z.support.card) z := by
  by_cases hn : b = 0
  · have e := closed_zero hj hc eb (by rw [hn, map_zero])
    subst z
    exact ⟨0, (Graded ..).zero_mem, map_zero _, by simp⟩
  have pos := card_pos.mpr (Finsupp.support_nonempty_iff.mpr hn)
  obtain ⟨s, hs⟩ := card_eq_one.mp (show b.support.card = 1 by omega)
  have mem : s ∈ b.support := hs.symm ▸ mem_singleton_self s
  have grad : s.len = d+1 ∧ s.head = 1 := (Finsupp.mem_supported _ _).mp hb mem
  have ne := Finsupp.mem_support_iff.mp mem
  have eq : b = b s • one s := by
    conv_lhs => rw [expand b, hs, sum_singleton]
  have adm : admissible d L J c ((b s)⁻¹ • z) := by
    refine ⟨s, grad.1, grad.2, ?_⟩
    have e := congrArg (fun y : Chain H => (b s)⁻¹ • y) eb
    rw [show bd b = b s • bd (one s) from (congrArg bd eq).trans (map_smul ..),
      inv_smul_smul₀ ne] at e
    rw [smul_sub, smul_comm (b s)⁻¹ (c : ℚ)] at e
    rw [map_smul, map_smul, e]
  obtain ⟨u, hu, eu, cu⟩ := iterate hd he hj hc adm
  rw [Finsupp.support_smul_eq (inv_ne_zero ne)] at cu
  exact ⟨b s • u, (Graded ..).smul_mem _ hu, by rw [map_smul, eu, smul_inv_smul₀ ne],
    (card_le_card Finsupp.support_smul).trans cu⟩

#print axioms scale
#print axioms retract
#print axioms single

end WeightProof.Orbit
