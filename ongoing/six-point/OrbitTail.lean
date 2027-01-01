import OrbitPair

/-!
# An obstruction from iterating two padded exterior terms

As long as both terms lie in the padded subgroup, pull them back and
apply the first homomorphism. If one leaves the subgroup, the pair
estimate applies. If a cycle lies in the span of its predecessors,
their span is invariant under the shift. On this space subtracting the
exterior scalar is invertible, so the preceding witnesses fill the input.

All tests through N iterations cost at most twice N additional terms.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.Elimination SixPoint.Four
open scoped Classical
open Finset

namespace WeightProof.OrbitTail

variable {G H : Type} [Group G] [Group H] {d n m : ℕ}
  {L J : G →* H} {c : ℤ} {z : Chain G} {b : Chain H}

def rel (x : ℕ → Chain G) (n : ℕ) : Prop :=
  x n ∈ Submodule.span ℚ (Set.range fun i : Fin n => x i.val)

private theorem big (hc : 2 ≤ c.natAbs) : (1 : ℚ) < |(c : ℚ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ← Nat.cast_one (R := ℚ)]
  exact Nat.cast_lt.mpr hc

/-- A linear dependence of the latest cycle on earlier ones allows inversion
on the generated space. The cost only uses the preceding witnesses. -/
theorem dependent (x w : ℕ → Chain G) (g : G → G) (hc : 2 ≤ c.natAbs)
    (step : ∀ i, x (i+1) = send g (x i)) (h : rel x n)
    (hw : ∀ i < n, w i ∈ Graded G (d+1))
    (cw : ∀ i < n, (w i).support.card ≤ m)
    (ew : ∀ i < n, bd (w i) = x (i+1) - (c : ℚ) • x i) :
    Filled d (m*n) (x 0) := by
  let V := Submodule.span ℚ (Set.range fun i : Fin n => x i.val)
  have fin : FiniteDimensional ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have mem (i) (hi : i ≤ n) : x i ∈ V := by
    rcases hi.eq_or_lt with rfl | hi
    · exact h
    exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  let D : Chain G →ₗ[ℚ] Chain G := send g - (c : ℚ) • LinearMap.id
  have eq (i) : D (x i) = x (i+1) - (c : ℚ) • x i := by rw [step]; rfl
  have dc : V ≤ V.comap D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change D (x i.val) ∈ V
    rw [eq]
    exact V.sub_mem (mem _ i.isLt) (V.smul_mem _ (mem _ i.isLt.le))
  have di : Function.Injective ⇑D := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    change send g u - (c : ℚ) • u = 0 at hu
    by_contra hn
    have hu' : |(c : ℚ)| * norm₁ u ≤ norm₁ u := by
      rw [← Orbit.scale hc, ← sub_eq_zero.mp hu]
      exact norm_map (Slat.map g) u
    exact hu'.not_gt (lt_mul_of_one_lt_left (norm_pos hn) (big hc))
  let f : V →ₗ[ℚ] V := D.restrict (fun _ hx => dc hx)
  have fi : Function.Injective f :=
    fun _ _ e => Subtype.ext (di (congrArg Subtype.val e))
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective fi ⟨x 0, mem 0 (Nat.zero_le _)⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp u.prop
  have e : D u.val = x 0 := congrArg Subtype.val hu
  refine ⟨∑ i : Fin n, a i • w i.val,
    (Graded ..).sum_mem fun i _ => (Graded ..).smul_mem _ (hw _ i.isLt), ?_, ?_⟩
  · rw [← e, ← ha, map_sum, map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul, map_smul, eq, ew _ i.isLt]
  refine (Cone.sum_bound _ _ m (fun i _ =>
    (card_le_card Finsupp.support_smul).trans (cw _ i.isLt))).trans ?_
  rw [card_univ, Fintype.card_fin, Nat.mul_comm]

omit [Group G] in
private theorem independence {I : Type} (x : ℕ → Chain G) (a : I → ℕ)
    (ha : Function.Injective a) (hn : ∀ i, ¬ rel x (a i)) :
    LinearIndependent ℚ (fun i => x (a i)) := by
  apply linearIndependent_iff'.mpr
  intro T f hf i hi
  by_contra he
  let S := T.filter fun j => f j ≠ 0
  obtain ⟨j,hj,hmax⟩ := exists_max_image S a ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  have hj' := (mem_filter.mp hj).2
  have zero : ∑ k ∈ S, f k • x (a k) = 0 := by
    rw [sum_subset (filter_subset _ _), hf]
    intro k hk hk'
    have h : f k = 0 := by_contra fun e => hk' (mem_filter.mpr ⟨hk,e⟩)
    rw [h,zero_smul]
  apply hn j
  let V := Submodule.span ℚ (Set.range fun i : Fin (a j) => x i.val)
  have total : ∑ k ∈ S.erase j, f k • x (a k) ∈ V := by
    refine V.sum_mem fun k hk => V.smul_mem _ ?_
    obtain ⟨hne,hk⟩ := mem_erase.mp hk
    have lt := lt_of_le_of_ne (hmax k hk) (ha.ne hne)
    exact Submodule.subset_span ⟨⟨_,lt⟩,rfl⟩
  rw [sum_erase_eq_sub hj, zero, zero_sub, V.neg_mem_iff, V.smul_mem_iff hj'] at total
  exact total

/-- Both exterior terms are present and each label is padded. -/
def Pure (J : G →* H) (b : Chain H) : Prop :=
  b.support.card = 2 ∧ ∀ s ∈ b.support, ∀ u ∈ entries s, u ∈ J.range

private def stage (d : ℕ) (L J : G →* H) (c : ℤ)
    (z : Chain G) (b : Chain H) : Prop :=
  z ∈ Cycle G d ∧ b ∈ Graded H (d+1) ∧
  bd b = push L z - (c : ℚ) • push J z ∧ b.support.card ≤ 2

private theorem pure_of_price (hd : 4 ≤ d) (he : Even d)
    (hj : Function.Injective J) (hc : 2 ≤ c.natAbs) (h : stage d L J c z b)
    (hn : ¬ Filled d (OrbitPair.price d z.support.card) z) : Pure J b := by
  obtain ⟨hz,hb,eb,hs⟩ := h
  constructor
  · by_contra h'
    obtain ⟨p,hp,ep,cp⟩ := Orbit.single (by omega) he hj hc hb eb (by omega)
    exact hn ⟨p,hp,ep,cp.trans (Nat.le_add_right ..)⟩
  intro t ht
  by_contra h'
  exact hn (OrbitPair.pair hd he hj hc hz hb eb hs ⟨t,ht,h'⟩)

private theorem next (r : H → G) (hr : Function.LeftInverse r J)
    (h : stage d L J c z b) (p : Pure J b) :
    let w := send r b
    let x := send (r ∘ L) z
    let B := send (L ∘ r) b
    w ∈ Graded G (d+1) ∧ w.support.card ≤ 2 ∧ bd w = x - (c : ℚ) • z ∧
    stage d L J c x B := by
  obtain ⟨hz,hb,eb,hs⟩ := h
  let w := send r b
  let x := send (r ∘ L) z
  have hw : w ∈ Graded G (d+1) :=
    send_graded _ (by simpa only [map_one] using hr 1) hb
  have cw : w.support.card ≤ 2 := (Cone.map_bound (Slat.map r) _).trans hs
  have ew : push J w = b := by
    unfold w
    rw [expand b]
    simp only [map_sum, map_smul, push_one, send_one]
    exact sum_congr rfl fun s ht => by rw [Orbit.retract r hr s (p.2 s ht)]
  have ex : bd w = x - (c : ℚ) • z := by
    have e := congrArg (send r) eb
    rw [← ew, bd_push, map_sub, map_smul] at e
    change send r (send J (bd w)) =
      send r (send L z) - (c : ℚ) • send r (send J z) at e
    rwa [send_send, send_send, send_send, hr.id, send_id, send_id] at e
  have ey : push J x = push L z := by
    have e := congrArg (push J) ex
    rw [← bd_push, ew, eb, map_sub, map_smul] at e
    exact (sub_left_inj.mp e).symm
  have eB : send (L ∘ r) b = push L w := (send_send L r b).symm
  refine ⟨hw,cw,ex,?_⟩
  change stage d L J c x (send (L ∘ r) b)
  rw [eB]
  refine ⟨?_, push_graded _ hw, ?_, (Cone.map_bound (Slat.map L) _).trans cw⟩
  · rw [← sub_add_cancel x ((c : ℚ) • z), ← ex]
    exact (Cycle G d).add_mem (boundary_le ⟨_,hw,rfl⟩) ((Cycle G d).smul_mem _ hz)
  rw [bd_push, ex, map_sub, map_smul, ey]

private theorem propagate (hc : 2 ≤ c.natAbs)
    (r : H → G) (hr : Function.LeftInverse r J)
    (h : stage d L J c z b) (p : Pure J b)
    (hn : ¬ Filled d (m+2) z) : ¬ Filled d m (send (r ∘ L) z) := by
  obtain ⟨hw,cw,ew,_⟩ := next r hr h p
  rintro ⟨u,hu,eu,cu⟩
  have nc : (c : ℚ) ≠ 0 := abs_pos.mp (lt_trans zero_lt_one (big hc))
  apply hn
  refine ⟨(c : ℚ)⁻¹ • (u - send r b), (Graded ..).smul_mem _ ((Graded ..).sub_mem hu hw), ?_,
    (card_le_card Finsupp.support_smul).trans ((Cone.sub_bound ..).trans (Nat.add_le_add cu cw))⟩
  rw [map_smul, map_sub, eu, ew, sub_sub_cancel, inv_smul_smul₀ nc]

private theorem price_le {u v : ℕ} (h : u ≤ v) : OrbitPair.price d u ≤ OrbitPair.price d v :=
  Nat.add_le_add (Nat.mul_le_mul_left _ h)
    (Nat.mul_le_mul_right _ (Nat.add_le_add h (Nat.mul_le_mul_right _ h)))

/-- If the budget through N steps fails, both terms remain padded and
the first N+1 shifted cycles are linearly independent. -/
theorem horizon (hd : 4 ≤ d) (he : Even d) (r : H → G) (hr : Function.LeftInverse r J)
    (hc : 2 ≤ c.natAbs) (hz : z ∈ Cycle G d) (hb : b ∈ Graded H (d+1))
    (eb : bd b = push L z - (c : ℚ) • push J z) (hs : b.support.card ≤ 2)
    (N : ℕ) (hn : ¬ Filled d (OrbitPair.price d z.support.card + 2*N) z) :
    (∀ i ≤ N, Pure J ((send (L ∘ r))^[i] b)) ∧
      LinearIndependent ℚ (fun i : Fin (N+1) => (send (r ∘ L))^[i.val] z) := by
  let x (i : ℕ) := (send (r ∘ L))^[i] z
  let B (i : ℕ) := (send (L ∘ r))^[i] b
  let w (i) := send r (B i)
  let m := OrbitPair.price d z.support.card
  have step (i) : x (i+1) = send (r ∘ L) (x i) := Function.iterate_succ_apply' _ _ _
  have ext (i) : B (i+1) = send (L ∘ r) (B i) := Function.iterate_succ_apply' _ _ _
  have bound (i) : (x i).support.card ≤ z.support.card := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [step]
      exact (Cone.map_bound (Slat.map (r ∘ L)) _).trans ih
  have pure (i) (hi : i ≤ N) (h : stage d L J c (x i) (B i))
      (h' : ¬ Filled d (m + 2*(N-i)) (x i)) : Pure J (B i) := by
    apply pure_of_price hd he hr.injective hc h
    rintro ⟨p,hp,ep,cp⟩
    exact h' ⟨p,hp,ep,cp.trans ((price_le (d := d) (bound i)).trans (Nat.le_add_right ..))⟩
  have all (i) (hi : i ≤ N) :
      stage d L J c (x i) (B i) ∧ ¬ Filled d (m + 2*(N-i)) (x i) := by
    induction i with
    | zero => exact ⟨⟨hz,hb,eb,hs⟩, hn⟩
    | succ i ih =>
      obtain ⟨h,h'⟩ := ih (by omega)
      have p := pure i (by omega) h h'
      rw [step,ext]
      refine ⟨(next r hr h p).2.2.2, propagate hc r hr h p ?_⟩
      rwa [show m + 2*(N - (i+1)) + 2 = m + 2*(N-i) by omega]
  have ok (i) (hi : i ≤ N) := pure i hi (all i hi).1 (all i hi).2
  have wit (i) (hi : i < N) := next r hr (all i hi.le).1 (ok i hi.le)
  refine ⟨ok, independence x (fun i : Fin (N+1) => i.val) Fin.val_injective ?_⟩
  intro i h
  obtain ⟨u,hu,eu,cu⟩ := dependent (d := d) (m := 2) x w _ hc step h
    (fun j hj => (wit j (hj.trans_le (Nat.le_of_lt_succ i.isLt))).1)
    (fun j hj => (wit j (hj.trans_le (Nat.le_of_lt_succ i.isLt))).2.1)
    (fun j hj => by rw [step]; exact (wit j (hj.trans_le (Nat.le_of_lt_succ i.isLt))).2.2.1)
  exact hn ⟨u,hu,eu,cu.trans (by omega)⟩

/-- A nonboundary pair must stay in the padded image indefinitely, with
independent cycle vectors at every step. -/
def Escapes (L J : G →* H) (z : Chain G) (b : Chain H) : Prop :=
  ∀ r : H → G, Function.LeftInverse r J →
    (∀ i : ℕ, Pure J ((send (L ∘ r))^[i] b)) ∧
      LinearIndependent ℚ (fun i : ℕ => (send (r ∘ L))^[i] z)

theorem necessary (hd : 4 ≤ d) (he : Even d)
    (hc : 2 ≤ c.natAbs) (hz : z ∈ Cycle G d) (hb : b ∈ Graded H (d+1))
    (eb : bd b = push L z - (c : ℚ) • push J z) (hs : b.support.card ≤ 2)
    (hn : z ∉ Boundary G d) : Escapes L J z b := by
  intro r hr
  have hh (n : ℕ) := horizon hd he r hr hc hz hb eb hs n
    (by rintro ⟨u,hu,eu,_⟩; exact hn ⟨u,hu,eu⟩)
  let x (i : ℕ) := (send (r ∘ L))^[i] z
  refine ⟨fun i => (hh i).1 i le_rfl, independence x id Function.injective_id ?_⟩
  intro i h
  apply (linearIndependent_iff_notMem_span.mp (hh i).2) (Fin.last i)
  apply Submodule.span_mono _ h
  rintro _ ⟨v,rfl⟩
  exact ⟨v.castSucc, ⟨Set.mem_univ _, fun hv =>
    (Nat.ne_of_lt v.isLt) (congrArg Fin.val hv)⟩, rfl⟩

/-- A single return of the shifted cycle suffices, even if its period
is unrelated to the support of the input. -/
theorem returns (hd : 4 ≤ d) (he : Even d) (r : H → G) (hr : Function.LeftInverse r J)
    (hc : 2 ≤ c.natAbs) (hz : z ∈ Cycle G d) (hb : b ∈ Graded H (d+1))
    (eb : bd b = push L z - (c : ℚ) • push J z) (hs : b.support.card ≤ 2)
    (p q : ℕ) (hp : p < q) (e : (send (r ∘ L))^[p] z = (send (r ∘ L))^[q] z) :
    Filled d (OrbitPair.price d z.support.card + 2*q) z := by
  by_contra hn
  have h := (horizon hd he r hr hc hz hb eb hs q hn).2.injective
  have eq : (⟨p,by omega⟩ : Fin (q+1)) = Fin.last q := h e
  exact (Nat.ne_of_lt hp) (congrArg Fin.val eq)

#print axioms dependent
#print axioms horizon
#print axioms necessary
#print axioms returns

end WeightProof.OrbitTail
