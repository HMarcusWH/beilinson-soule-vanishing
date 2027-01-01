import Elimination
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Specialization of a bounded integral pencil

Eliminate columns at a chosen integer parameter while recording the same
operations over ℤ[X]. A size bound rules out accidental zeros upon
specialization. At a terminal column, descending through the coefficients
of the polynomial relation then tests membership in a rational submodule.
-/

noncomputable section
set_option autoImplicit false

open Finset Polynomial
open SixPoint.Elimination

namespace SixPoint.Pencil

/-- A certificate for a polynomial of coefficient one-norm at most `D`.
Keeping the expression before cancellation makes the pivot bound immediate. -/
private inductive Bound : ℕ → ℤ[X] → Prop
  | const {D : ℕ} (a : ℤ) (ha : a.natAbs ≤ D) : Bound D (C a)
  | shift {D p} : Bound D p → Bound D (X * p)
  | sub {D E p q} : Bound D p → Bound E q → Bound (D + E) (p - q)

private theorem Bound.scale {D E : ℕ} {a : ℤ} {p : ℤ[X]}
    (ha : a.natAbs ≤ D) (hp : Bound E p) : Bound (D * E) (C a * p) := by
  induction hp with
  | const b hb =>
    rw [← map_mul]
    exact .const _ (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb)
  | shift _ ih =>
    rw [mul_left_comm]
    exact .shift ih
  | sub _ _ ih ig =>
    rw [Nat.mul_add, mul_sub]
    exact .sub ih ig

private theorem Bound.mul {D E : ℕ} {p q : ℤ[X]} (hp : Bound D p) (hq : Bound E q) :
    Bound (D * E) (p * q) := by
  induction hp with
  | const _ ha => exact Bound.scale ha hq
  | shift _ ih =>
    rw [mul_assoc]
    exact .shift ih
  | sub _ _ ih ig =>
    rw [Nat.add_mul, sub_mul]
    exact .sub ih ig

private theorem Bound.entry {D : ℕ} {p : ℤ[X]} (hp : Bound D p) (n : ℕ) :
    (p.coeff n).natAbs ≤ D := by
  induction hp generalizing n with
  | const a ha =>
    rw [coeff_C]
    split
    · exact ha
    · exact Nat.zero_le _
  | shift _ ih =>
    cases n with
    | zero => rw [coeff_X_mul_zero]; exact Nat.zero_le _
    | succ n => rw [coeff_X_mul]; exact ih n
  | sub _ _ ih ig =>
    rw [coeff_sub]
    exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (ih n) (ig n))

/-- The first nonzero coefficient would have to be divisible by the root. -/
private theorem vanish {D : ℕ} {c : ℤ} (hc : D < c.natAbs) {p : ℤ[X]}
    (hp : ∀ i, (p.coeff i).natAbs ≤ D) (he : p.eval c = 0) : p = 0 := by
  have low {q : ℤ[X]} (hq : (q.coeff 0).natAbs ≤ D) (hr : q.IsRoot c) :
      q.coeff 0 = 0 := by
    by_contra hn
    exact hc.not_ge ((Int.natAbs_le_of_dvd_ne_zero hr.dvd_coeff_zero hn).trans hq)
  ext n
  rw [coeff_zero]
  induction n generalizing p with
  | zero => exact low (hp 0) he
  | succ n ih =>
    obtain ⟨q, rfl⟩ := X_dvd_iff.mpr (low (hp 0) he)
    have hn : c ≠ 0 := Int.natAbs_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
    rw [eval_mul, eval_X] at he
    rw [coeff_X_mul]
    exact ih (fun i => by rw [← coeff_X_mul]; exact hp _) ((mul_eq_zero.mp he).resolve_left hn)

variable {I J V : Type*} [AddCommGroup V] [Module ℚ V]

private def atInt (c : ℤ) : (ℕ →₀ V) →ₗ[ℚ] V :=
  Finsupp.lsum ℚ (fun i => (c : ℚ)^i • LinearMap.id)

private theorem atInt_shift (c : ℤ) (u : ℕ →₀ V) :
    atInt c (u.mapDomain Nat.succ) = (c : ℚ) • atInt c u := by
  rw [atInt, Finsupp.lsum_apply, Finsupp.lsum_apply,
    Finsupp.sum_mapDomain_index_inj Nat.succ_injective]
  simp only [Finsupp.sum, Finset.smul_sum, LinearMap.smul_apply, LinearMap.id_apply,
    pow_succ', mul_smul]

/-- `u` is a vector polynomial specializing to `x`. Its image under `A + X B`
is the family `p` of integral polynomials. -/
private def Rep (A B : J → V →ₗ[ℚ] ℚ) (P : Submodule ℚ V) (c : ℤ)
    (p : J → ℤ[X]) (x : V) : Prop :=
  (∀ j, (((p j).eval c : ℤ) : ℚ) = (A j + (c : ℚ) • B j) x) ∧
  ∃ u : ℕ →₀ V, atInt c u = x ∧ (∀ n, u n ∈ P) ∧
    (∀ j, ((p j).coeff 0 : ℚ) = A j (u 0)) ∧
    (∀ j n, ((p j).coeff (n+1) : ℚ) = A j (u (n+1)) + B j (u n))

variable {A B : J → V →ₗ[ℚ] ℚ} {P : Submodule ℚ V} {c : ℤ}
  {p q : J → ℤ[X]} {x y : V}

private theorem Rep.sub (hp : Rep A B P c p x) (hq : Rep A B P c q y) :
    Rep A B P c (fun j => p j - q j) (x - y) := by
  obtain ⟨ep, u, eu, hu, h0, h1⟩ := hp
  obtain ⟨eq, v, ev, hv, g0, g1⟩ := hq
  refine ⟨fun j => ?_, u - v, ?_, fun n => ?_, fun j => ?_, fun j n => ?_⟩
  · rw [eval_sub, Int.cast_sub, ep, eq, map_sub]
  · rw [map_sub, eu, ev]
  · exact P.sub_mem (hu n) (hv n)
  · rw [coeff_sub, Int.cast_sub, h0, g0, Finsupp.sub_apply, map_sub]
  · rw [coeff_sub, Int.cast_sub, h1, g1, add_sub_add_comm, Finsupp.sub_apply,
      Finsupp.sub_apply, map_sub, map_sub]

private theorem Rep.scale (hp : Rep A B P c p x) (a : ℤ) :
    Rep A B P c (fun j => C a * p j) ((a : ℚ) • x) := by
  obtain ⟨ep, u, eu, hu, h0, h1⟩ := hp
  refine ⟨fun j => ?_, (a : ℚ) • u, ?_, fun n => ?_, fun j => ?_, fun j n => ?_⟩
  · rw [eval_mul, eval_C, Int.cast_mul, ep, map_smul, smul_eq_mul]
  · rw [map_smul, eu]
  · exact P.smul_mem _ (hu n)
  · rw [coeff_C_mul, Int.cast_mul, h0, Finsupp.smul_apply, map_smul, smul_eq_mul]
  · rw [coeff_C_mul, Int.cast_mul, h1, mul_add, Finsupp.smul_apply, Finsupp.smul_apply,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem Rep.shift (hp : Rep A B P c p x) :
    Rep A B P c (fun j => X * p j) ((c : ℚ) • x) := by
  obtain ⟨ep, u, eu, hu, h0, h1⟩ := hp
  let v := u.mapDomain Nat.succ
  have v0 : v 0 = 0 := Finsupp.mapDomain_of_notMem_range u 0 (by simp)
  have vs (n : ℕ) : v (n+1) = u n :=
    Finsupp.mapDomain_apply_of_injective Nat.succ_injective u n
  refine ⟨fun j => ?_, v, (atInt_shift ..).trans (by rw [eu]), fun n => ?_,
    fun j => ?_, fun j n => ?_⟩
  · rw [eval_mul, eval_X, Int.cast_mul, ep, map_smul, smul_eq_mul]
  · cases n with
    | zero => rw [v0]; exact P.zero_mem
    | succ n => rw [vs]; exact hu n
  · rw [coeff_X_mul_zero, Int.cast_zero, v0, map_zero]
  · rw [coeff_X_mul, vs]
    cases n with
    | zero => rw [h0, v0, map_zero (B j), add_zero]
    | succ n => rw [vs, h1]

private theorem Rep.mul (hp : Rep A B P c p x) {D : ℕ} {r : ℤ[X]} (hr : Bound D r) :
    Rep A B P c (fun j => r * p j) (((r.eval c : ℤ) : ℚ) • x) := by
  induction hr with
  | const a _ =>
    rw [eval_C]
    exact hp.scale a
  | shift _ ih =>
    simp only [eval_mul, eval_X, Int.cast_mul, mul_smul, mul_assoc]
    exact ih.shift
  | sub _ _ ih ig =>
    simp only [eval_sub, Int.cast_sub, sub_smul, sub_mul]
    exact ih.sub ig

private def Column (A B : J → V →ₗ[ℚ] ℚ) (P : Submodule ℚ V) (c : ℤ)
    (D : ℕ) (x : V) : Prop :=
  ∃ p : J → ℤ[X], (∀ j, Bound D (p j)) ∧ Rep A B P c p x

private theorem initial {D : ℕ} (hx : x ∈ P)
    (ha : ∀ j, Small D (A j x)) (hb : ∀ j, Small D (B j x)) :
    Column A B P c (D + D) x := by
  choose a ha ea using ha
  choose b hb eb using hb
  refine ⟨fun j => C (a j) - X * C (-b j), fun j =>
    .sub (.const _ (ha j)) (.shift (.const _ (by rw [Int.natAbs_neg]; exact hb j))),
    fun j => ?_, Finsupp.single 0 x, ?_, fun n => ?_, fun j => ?_, fun j n => ?_⟩
  · rw [eval_sub, eval_C, eval_mul, eval_X, eval_C, Int.cast_sub, Int.cast_mul, Int.cast_neg,
      ea, eb, mul_neg, sub_neg_eq_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  · rw [atInt, Finsupp.lsum_single, pow_zero, one_smul, LinearMap.id_apply]
  · cases n with
    | zero => rw [Finsupp.single_eq_same]; exact hx
    | succ n => rw [Finsupp.single_eq_of_ne (Nat.succ_ne_zero _)]; exact P.zero_mem
  · rw [coeff_sub, coeff_C_zero, coeff_X_mul_zero, sub_zero, ea, Finsupp.single_eq_same]
  · rw [coeff_sub, coeff_X_mul, coeff_C_of_ne_zero (Nat.succ_ne_zero _),
      Finsupp.single_eq_of_ne (Nat.succ_ne_zero _), map_zero (A j), zero_add]
    cases n with
    | zero => rw [coeff_C_zero, zero_sub, neg_neg, eb, Finsupp.single_eq_same]
    | succ n =>
      rw [coeff_C_of_ne_zero (Nat.succ_ne_zero _), sub_zero, Int.cast_zero,
        Finsupp.single_eq_of_ne (Nat.succ_ne_zero _), map_zero (B j)]

private theorem Column.pivot {D : ℕ} (hx : Column A B P c D x)
    (hy : Column A B P c D y) (j : J) :
    Column A B P c (D * D + D * D)
      ((A j + (c : ℚ) • B j) x • y - (A j + (c : ℚ) • B j) y • x) := by
  obtain ⟨p, hp, ep⟩ := hx
  obtain ⟨q, hq, eq⟩ := hy
  rw [← ep.1, ← eq.1]
  exact ⟨_, fun k => .sub ((hp j).mul (hq k)) ((hq j).mul (hp k)),
    (eq.mul (hp j)).sub (ep.mul (hq j))⟩


/-- The vector polynomials in the kernel of the formal pencil form
a rational vector space, even with a subspace constraint on coefficients. -/
private def solutions (A B : J → V →ₗ[ℚ] ℚ) (P : Submodule ℚ V) :
    Submodule ℚ (ℕ →₀ V) where
  carrier := {u | (∀ n, u n ∈ P) ∧ (∀ j, A j (u 0) = 0) ∧
    ∀ j n, A j (u (n+1)) + B j (u n) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu, au, bu⟩ ⟨hv, av, bv⟩
    refine ⟨fun n => P.add_mem (hu n) (hv n), fun j => ?_, fun j n => ?_⟩
    · rw [Finsupp.add_apply, map_add, au, av, add_zero]
    · rw [Finsupp.add_apply, Finsupp.add_apply, map_add (A j), map_add (B j),
        add_add_add_comm,
        bu, bv, add_zero]
  smul_mem' := by
    rintro a u ⟨hu, au, bu⟩
    refine ⟨fun n => P.smul_mem a (hu n), fun j => ?_, fun j n => ?_⟩
    · rw [Finsupp.smul_apply, map_smul, au, smul_zero]
    · rw [Finsupp.smul_apply, Finsupp.smul_apply, map_smul, map_smul,
        ← smul_add, bu, smul_zero]

private theorem Column.terminal {D : ℕ}
    (hc : D < c.natAbs) (hx : Column A B P c D x)
    (hz : ∀ j, (A j + (c : ℚ) • B j) x = 0) :
    x ∈ (solutions A B P).map (atInt c) := by
  obtain ⟨p, hp, ep, u, eu, hu, h0, h1⟩ := hx
  have he (j : J) : p j = 0 :=
    vanish hc (hp j).entry (Int.cast_eq_zero.mp ((ep j).trans (hz j)))
  refine ⟨u, ⟨hu, fun j => ?_, fun j n => ?_⟩, eu⟩
  · rw [← h0 j, he, coeff_zero, Int.cast_zero]
  · rw [← h1 j n, he, coeff_zero, Int.cast_zero]


private theorem le_budget (m D : ℕ) : D ≤ budget m D := by
  induction m generalizing D with
  | zero => exact le_rfl
  | succ m ih =>
    apply le_trans _ (ih _)
    cases D with
    | zero => exact Nat.zero_le _
    | succ D =>
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos D)).trans (Nat.le_add_right _ _)

/-- Cross multiplication at a nonzero specialized pivot lifts integrally.
No estimate on the rational coefficients of a kernel vector is used. -/
private theorem reduce
    (m D : ℕ) (hc : budget m D < c.natAbs) (S : Finset I) (v : I → V)
    (hs : S.card ≤ m) (hv : ∀ i ∈ S, Column A B P c D (v i))
    (f : I → ℚ) (hf : ∀ j, (A j + (c : ℚ) • B j) (∑ i ∈ S, f i • v i) = 0) :
    ∑ i ∈ S, f i • v i ∈ (solutions A B P).map (atInt c) := by
  classical
  let W := (solutions A B P).map (atInt c)
  induction m generalizing D S v with
  | zero =>
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs), sum_empty]
    exact W.zero_mem
  | succ m ih =>
    let R (j) := A j + (c : ℚ) • B j
    by_cases h : ∀ i ∈ S, ∀ j, R j (v i) = 0
    · exact W.sum_mem fun i hi => W.smul_mem _
        ((hv i hi).terminal (lt_of_le_of_lt (le_budget ..) hc) (h i hi))
    push Not at h
    obtain ⟨i, hi, j, hj⟩ := h
    let a := R j (v i)
    let L : V →ₗ[ℚ] V := a • LinearMap.id - (R j).smulRight (v i)
    have hL (x : V) : L x = a • x - R j x • v i := rfl
    have hs' : (S.erase i).card ≤ m := by
      rw [← card_erase_add_one hi] at hs
      exact Nat.le_of_succ_le_succ hs
    have hv' (k : I) (hk : k ∈ S.erase i) :
        Column A B P c (D * D + D * D) (L (v k)) :=
      (hv i hi).pivot (hv k (mem_of_mem_erase hk)) j
    have heq : ∑ k ∈ S.erase i, f k • L (v k) = a • ∑ k ∈ S, f k • v k := by
      calc
        _ = ∑ k ∈ S, f k • L (v k) := by
          rw [← add_sum_erase _ (fun k => f k • L (v k)) hi]
          have hz : L (v i) = 0 := sub_self (a • v i)
          rw [hz, smul_zero, zero_add]
        _ = L (∑ k ∈ S, f k • v k) := by simp only [map_sum, map_smul]
        _ = _ := by rw [hL, show R j _ = 0 from hf j, zero_smul, sub_zero]
    have hr := ih _ hc _ (fun k => L (v k)) hs' hv'
      (fun r => by rw [heq, map_smul, hf, smul_zero])
    rw [heq] at hr
    simpa only [inv_smul_smul₀ (show a ≠ 0 from hj)] using W.smul_mem a⁻¹ hr

/-- A specialized relation on small integral columns lifts to a polynomial
relation with rational vector coefficients. One may take `P` to be the
span of the original columns. The parameter need only exceed the pivot
budget in absolute value, regardless of the rational multipliers `f`. -/
theorem lift (A B : J → V →ₗ[ℚ] ℚ) (P : Submodule ℚ V)
    (m D : ℕ) (c : ℤ) (hc : budget m (D+D) < c.natAbs)
    (S : Finset I) (v : I → V) (hs : S.card ≤ m)
    (hv : ∀ i ∈ S, v i ∈ P)
    (ha : ∀ i ∈ S, ∀ j, Small D (A j (v i)))
    (hb : ∀ i ∈ S, ∀ j, Small D (B j (v i)))
    (f : I → ℚ) (hf : ∀ j, (A j + (c : ℚ) • B j) (∑ i ∈ S, f i • v i) = 0) :
    ∃ u : ℕ →₀ V, (u.sum fun i y => (c : ℚ)^i • y) = ∑ i ∈ S, f i • v i ∧
      (∀ n, u n ∈ P) ∧ (∀ j, A j (u 0) = 0) ∧
      ∀ j n, A j (u (n+1)) + B j (u n) = 0 := by
  obtain ⟨u, hu, eu⟩ := reduce m (D+D) hc S v hs
    (fun i hi => initial (hv i hi) (ha i hi) (hb i hi)) f hf
  exact ⟨u, eu, hu⟩

/-- Suppose a relation of the pencil `A + X B` propagates membership in
`W` from each coefficient to its predecessor. Then every specialized
relation on at most `m` columns in `P` belongs to `W`, provided the entries
of both matrices are integral of size at most `D` on those columns and
the parameter exceeds the indicated pivot budget in absolute value. -/
theorem specialize (A B : J → V →ₗ[ℚ] ℚ) (P W : Submodule ℚ V)
    (step : ∀ x y z, x ∈ P → y ∈ W → (∀ j, B j x + A j y = 0) →
      (∀ j, A j x + B j z = 0) → x ∈ W)
    (m D : ℕ) (c : ℤ) (hc : budget m (D+D) < c.natAbs)
    (S : Finset I) (v : I → V) (hs : S.card ≤ m)
    (hv : ∀ i ∈ S, v i ∈ P)
    (ha : ∀ i ∈ S, ∀ j, Small D (A j (v i)))
    (hb : ∀ i ∈ S, ∀ j, Small D (B j (v i)))
    (f : I → ℚ) (hf : ∀ j, (A j + (c : ℚ) • B j) (∑ i ∈ S, f i • v i) = 0) :
    ∑ i ∈ S, f i • v i ∈ W := by
  obtain ⟨u, eu, hu, h0, hs'⟩ := lift A B P m D c hc S v hs hv ha hb f hf
  have next (i : ℕ) (hi : u (i+1) ∈ W) : u i ∈ W := by
    apply step (u i) (u (i+1)) (if i = 0 then 0 else u (i-1)) (hu i) hi
    · intro j
      rw [add_comm]
      exact hs' j i
    · intro j
      cases i with
      | zero => rw [ite_eq_left rfl, map_zero (B j), add_zero, h0 j]
      | succ i => rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]; exact hs' j i
  have all (r i : ℕ) (hi : u.support.sup id < i + r) : u i ∈ W := by
    induction r generalizing i with
    | zero =>
      have h : i ∉ u.support := fun h => hi.not_ge (Finset.le_sup (f := id) h)
      rw [Finsupp.notMem_support_iff.mp h]
      exact W.zero_mem
    | succ r ih => exact next i (ih _ (by omega))
  rw [← eu, Finsupp.sum]
  apply W.sum_mem
  intro i _
  exact W.smul_mem _ (all (u.support.sup id + 1) i (by omega))

#print axioms lift
#print axioms specialize

end SixPoint.Pencil
