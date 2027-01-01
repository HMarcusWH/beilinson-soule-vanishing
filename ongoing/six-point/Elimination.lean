import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Chains
import Mathlib.Algebra.Module.BigOperators

/-!
# Bounded integral generators for the witnessed chain equations

The pivots below use integer arithmetic on the columns. The reconstruction
identity works simultaneously for every rational vector in the kernel.
No bound on its denominators, and no enumeration of the row set, is needed.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open Finset

namespace SixPoint.Elimination

/-- An integer in the interval from `-D` to `D`, viewed in ℚ. -/
def Small (D : ℕ) (x : ℚ) : Prop :=
  ∃ a : ℤ, a.natAbs ≤ D ∧ (a : ℚ) = x

/-- Each pivot forms a difference of two products. -/
def budget : ℕ → ℕ → ℕ
  | 0, D => D
  | m + 1, D => budget m (D * D + D * D)

private theorem le_budget (m D : ℕ) : D ≤ budget m D := by
  induction m generalizing D with
  | zero => exact le_rfl
  | succ m ih =>
    apply le_trans _ (ih _)
    cases D with
    | zero => exact Nat.zero_le _
    | succ D =>
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos D)).trans (Nat.le_add_right _ _)

private theorem smaller {B D : ℕ} {x : ℚ} (h : Small B x) (hb : B ≤ D) : Small D x := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha.trans hb, rfl⟩

private theorem product {B D : ℕ} {x y : ℚ} (hx : Small B x) (hy : Small D y) :
    Small (B * D) (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a*b, by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb, Int.cast_mul ..⟩

private theorem difference {B D : ℕ} {x y : ℚ} (hx : Small B x) (hy : Small D y) :
    Small (B + D) (x - y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a-b, (Int.natAbs_sub_le ..).trans (Nat.add_le_add ha hb), Int.cast_sub ..⟩

section Linear
variable {I J V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Pivots preserve a private coordinate for each surviving column.
Only the eliminated coordinates may become shared. -/
theorem separate (A : J → V →ₗ[ℚ] ℚ) (P : ℕ → V → Prop)
    (mono : ∀ {D E x}, D ≤ E → P D x → P E x)
    (pivot : ∀ {D c e x y}, Small D c → Small D e → P D x → P D y →
      P (D * D + D * D) (c • x - e • y))
    (m D : ℕ) (S : Finset I) (v : I → V) (hs : S.card ≤ m)
    (hv : ∀ i ∈ S, P D (v i))
    (ha : ∀ i ∈ S, ∀ j, Small D (A j (v i)))
    (coord : I → V →ₗ[ℚ] ℚ) (active : I → Prop)
    (sep : ∀ i ∈ S, ∀ j, active j → j ≠ i → coord j (v i) = 0) :
    ∃ (T : Finset I) (w : I → V) (q : ℚ), T ⊆ S ∧
      (∀ i ∈ T, P (budget m D) (w i) ∧ ∀ j, A j (w i) = 0) ∧
      (∀ i ∈ T, ∀ j, active j → (j ∈ T ∨ j ∉ S) → j ≠ i → coord j (w i) = 0) ∧
      ∀ f : I → ℚ, (∀ j, A j (∑ i ∈ S, f i • v i) = 0) →
        ∑ i ∈ S, f i • v i = q • ∑ i ∈ T, f i • w i := by
  classical
  induction m generalizing D S v active with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst S
    exact ⟨∅, v, 1, Subset.rfl, by simp, by simp, by simp⟩
  | succ m ih =>
    by_cases h : ∀ i ∈ S, ∀ j, A j (v i) = 0
    · exact ⟨S, v, 1, Subset.rfl, fun i hi =>
        ⟨mono (le_budget ..) (hv i hi), h i hi⟩, fun i hi j hj _ => sep i hi j hj, fun _ _ => (one_smul ..).symm⟩
    push Not at h
    obtain ⟨i, hi, j, hj⟩ := h
    let c := A j (v i)
    let L : V →ₗ[ℚ] V := c • LinearMap.id - (A j).smulRight (v i)
    have hL (x : V) : L x = c • x - A j x • v i := rfl
    have hc : Small D c := ha i hi j
    have hs' : (S.erase i).card ≤ m := by
      rw [← card_erase_add_one hi] at hs
      exact Nat.le_of_succ_le_succ hs
    have hv' (k : I) (hk : k ∈ S.erase i) :
        P (D * D + D * D) (L (v k)) :=
      pivot hc (ha k (mem_of_mem_erase hk) j) (hv k (mem_of_mem_erase hk)) (hv i hi)
    have ha' (k : I) (hk : k ∈ S.erase i) (a : J) :
        Small (D * D + D * D) (A a (L (v k))) := by
      rw [hL, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact difference (product hc (ha k (mem_of_mem_erase hk) a))
        (product (ha k (mem_of_mem_erase hk) j) (ha i hi a))
    have sep' (k) (hk : k ∈ S.erase i) (l) (hl : active l ∧ l ≠ i) (hne : l ≠ k) :
        coord l (L (v k)) = 0 := by
      rw [hL, map_sub, map_smul, map_smul, sep k (mem_of_mem_erase hk) l hl.1 hne,
        sep i hi l hl.1 hl.2, smul_zero, smul_zero, sub_zero]
    obtain ⟨T, w, q, ht, hw, hsep, he⟩ := ih _ _ (fun k => L (v k)) hs' hv' ha'
      (fun l => active l ∧ l ≠ i) sep'
    refine ⟨T, w, c⁻¹ * q, ht.trans (erase_subset ..), hw, ?_, ?_⟩
    · intro k hk l hl ho hn
      rcases ho with h | h
      · exact hsep k hk l ⟨hl, (mem_erase.mp (ht h)).1⟩ (.inl h) hn
      · exact hsep k hk l ⟨hl, fun e => h (e.symm ▸ hi)⟩
          (.inr fun e => h (mem_of_mem_erase e)) hn
    intro f hf
    have heq : ∑ k ∈ S.erase i, f k • L (v k) = c • ∑ k ∈ S, f k • v k := by
      calc
        _ = ∑ k ∈ S, f k • L (v k) := by
          rw [← add_sum_erase _ (fun k => f k • L (v k)) hi]
          have hz : L (v i) = 0 := sub_self (c • v i)
          rw [hz, smul_zero, zero_add]
        _ = L (∑ k ∈ S, f k • v k) := by simp only [map_sum, map_smul]
        _ = _ := by rw [hL, hf, zero_smul, sub_zero]
    have hr := he f (fun a => by rw [heq, map_smul, hf, smul_zero])
    rw [mul_smul, ← hr, heq, inv_smul_smul₀ (show c ≠ 0 from hj)]

/-- At most `m` columns suffice to reconstruct all relations. `P` records
any additional size or grading conditions preserved by a pivot. -/
theorem reduce (A : J → V →ₗ[ℚ] ℚ) (P : ℕ → V → Prop)
    (mono : ∀ {D E x}, D ≤ E → P D x → P E x)
    (pivot : ∀ {D c e x y}, Small D c → Small D e → P D x → P D y →
      P (D * D + D * D) (c • x - e • y))
    (m D : ℕ) (S : Finset I) (v : I → V) (hs : S.card ≤ m)
    (hv : ∀ i ∈ S, P D (v i))
    (ha : ∀ i ∈ S, ∀ j, Small D (A j (v i))) :
    ∃ (T : Finset I) (w : I → V) (q : ℚ), T ⊆ S ∧
      (∀ i ∈ T, P (budget m D) (w i) ∧ ∀ j, A j (w i) = 0) ∧
      ∀ f : I → ℚ, (∀ j, A j (∑ i ∈ S, f i • v i) = 0) →
        ∑ i ∈ S, f i • v i = q • ∑ i ∈ T, f i • w i := by
  obtain ⟨T, w, q, ht, hw, _, he⟩ :=
    separate A P mono pivot m D S v hs hv ha (fun _ => 0) (fun _ => False)
      (fun _ _ _ h => h.elim)
  exact ⟨T, w, q, ht, hw, he⟩

end Linear

section Chains
variable {G H K : Type}

/-- Integer one-norm after collecting equal simplices. -/
def mass (x : Slat G →₀ ℤ) := ∑ s ∈ x.support, (x s).natAbs

/-- Rational chain represented by an integral chain of mass at most `D`. -/
def Mass (D : ℕ) (x : Chain G) : Prop :=
  ∃ u : Slat G →₀ ℤ, mass u ≤ D ∧ ofIntegral u = x

private theorem mass_zero : Mass 0 (0 : Chain G) := by
  exact ⟨0, by simp [mass], map_zero _⟩

private theorem mass_one (s : Slat G) : Mass 1 (one s) := by
  refine ⟨Finsupp.single s 1, ?_, by rw [ofIntegral_single, Int.cast_one, one_smul]⟩
  simp [mass]

private theorem mass_sub (x y : Slat G →₀ ℤ) : mass (x - y) ≤ mass x + mass y := by
  classical
  unfold mass
  calc
    _ ≤ ∑ t ∈ (x - y).support, ((x t).natAbs + (y t).natAbs) :=
      sum_le_sum fun t _ => Int.natAbs_sub_le (x t) (y t)
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply Nat.add_le_add <;> apply sum_le_sum_of_ne_zero <;>
        intro t _ ht <;> exact Finsupp.mem_support_iff.mpr (by intro h; simp [h] at ht)

private theorem mass_scale (x : Slat G →₀ ℤ) (c : ℤ) : mass (c • x) ≤ c.natAbs * mass x := by
  unfold mass
  rw [mul_sum]
  simp only [Finsupp.smul_apply, smul_eq_mul, Int.natAbs_mul]
  exact sum_le_sum_of_subset Finsupp.support_smul

private theorem mass_pivot {D B E : ℕ} {x y : Chain G} {c e : ℚ}
    (hc : Small D c) (he : Small D e) (hx : Mass B x) (hy : Mass E y) :
    Mass (D * B + D * E) (c • x - e • y) := by
  obtain ⟨a, ha, rfl⟩ := hc
  obtain ⟨b, hb, rfl⟩ := he
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨a • u - b • v, ?_, ?_⟩
  · exact (mass_sub ..).trans (Nat.add_le_add
      ((mass_scale ..).trans (Nat.mul_le_mul ha hu))
      ((mass_scale ..).trans (Nat.mul_le_mul hb hv)))
  · rw [map_sub, map_smul, map_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]

private theorem mass_coord {D : ℕ} {x : Chain G} (hx : Mass D x) (t : Slat G) :
    Small D (x t) := by
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨u t, le_trans ?_ hu, rfl⟩
  by_cases ht : t ∈ u.support
  · exact single_le_sum (f := fun s => (u s).natAbs) (fun _ _ => Nat.zero_le _) ht
  · rw [Finsupp.notMem_support_iff.mp ht]
    exact Nat.zero_le _

private theorem single_entry {I : Type} (s t : I) (a : ℤ) :
    ((Finsupp.single s a) t).natAbs ≤ a.natAbs := by
  classical
  rw [Finsupp.single_apply]
  split
  · exact le_rfl
  · exact Nat.zero_le _

private theorem bord_entry {I : Type} (s : Slat G) (f : Slat G → I) (t : I) :
    ((s.bord.mapDomain f) t).natAbs ≤ s.len + 1 - s.aug.natAbs := by
  induction s generalizing f with
  | tip => simp [bord]
  | add v s ih =>
    rw [bord, Finsupp.mapDomain_sub, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp, Finsupp.sub_apply, Finsupp.sub_apply]
    apply (Int.natAbs_sub_le ..).trans
    apply (Nat.add_le_add ((Int.natAbs_sub_le ..).trans
      (Nat.add_le_add (single_entry ..) (ih _))) (single_entry ..)).trans
    cases s <;> simp [len, aug]
    omega

variable [Group G] [Group H] [Group K]

/-- Row collisions after normalization cannot increase the per-column
bound, even when some vertices of the tuple agree. -/
theorem boundary_entry (s t : Slat G) : Small (s.len + 1) (bd (one s) t) := by
  rw [bd_one]
  exact ⟨s.delta t, (bord_entry s core t).trans (Nat.sub_le ..), rfl⟩

omit [Group G] in
private theorem one_entry (s t : Slat G) : Small 1 (one s t) :=
  mass_coord (mass_one s) t

private theorem graded_one {d : ℕ} {x : Chain G} (hx : x ∈ Graded G d)
    {s : Slat G} (hs : s ∈ x.support) : one s ∈ Graded G d :=
  Finsupp.single_mem_supported _ _ ((Finsupp.mem_supported _ _).mp hx hs)

private theorem entry_at_degree {d : ℕ} {x : Chain G} (hx : x ∈ Graded G d)
    {s : Slat G} (hs : s ∈ x.support) (t : Slat G) : Small (d + 1) (bd (one s) t) := by
  have he : s.len = d := ((Finsupp.mem_supported _ _).mp hx hs).1
  rw [← he]
  exact boundary_entry s t

/-- A rational filling with at most `k` nonzero terms. -/
def Filled (d k : ℕ) (z : Chain K) : Prop :=
  ∃ u ∈ Graded K (d+1), bd u = z ∧ u.support.card ≤ k

/-- An integral filling of a positive multiple with mass at most `k`. -/
def FilledMass (d k : ℕ) (z : Chain K) : Prop :=
  ∃ (u : Chain K) (a : ℕ), 0 < a ∧ u ∈ Graded K (d+1) ∧
    bd u = (a : ℚ) • z ∧ Mass k u

private theorem scale_fill {d k : ℕ} {z : Chain K} (hz : Filled d k z) (q : ℚ) :
    Filled d k (q • z) := by
  obtain ⟨u, hu, he, hk⟩ := hz
  exact ⟨q • u, (Graded ..).smul_mem q hu, by rw [map_smul, he],
    (card_le_card Finsupp.support_smul).trans hk⟩

omit [Group K] in
theorem mass_card {k : ℕ} {z : Chain K} (hz : Mass k z) :
    z.support.card ≤ k := by
  obtain ⟨u, hu, rfl⟩ := hz
  have he : (ofIntegral u).support = u.support := by
    ext s
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, ofIntegral_apply, Int.cast_ne_zero]
  rw [he]
  refine le_trans ?_ hu
  calc
    _ = ∑ _s ∈ u.support, 1 := by simp
    _ ≤ _ := sum_le_sum fun s hs => Int.natAbs_pos.mpr (Finsupp.mem_support_iff.mp hs)

/-- Dividing by the multiplicity cannot increase support. -/
theorem filled_of_mass {d k : ℕ} {z : Chain K} (h : FilledMass d k z) : Filled d k z := by
  obtain ⟨u, a, ha, hu, he, hk⟩ := h
  have h : Filled d k ((a : ℚ) • z) := ⟨u, hu, he, mass_card hk⟩
  have hn : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  simpa only [inv_smul_smul₀ hn] using scale_fill h (a : ℚ)⁻¹

private theorem fill_sum {I : Type*} {d k : ℕ} (T : Finset I) (y : I → Chain K)
    (hy : ∀ i ∈ T, Filled d k (y i)) :
    Filled d (T.card * k) (∑ i ∈ T, y i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, (Graded ..).zero_mem, by simp, by simp⟩
  | @insert i T hi ih =>
    obtain ⟨u, hu, eu, ku⟩ := hy i (mem_insert_self ..)
    obtain ⟨v, hv, ev, kv⟩ := ih (fun a ha => hy a (mem_insert_of_mem ha))
    refine ⟨u + v, (Graded ..).add_mem hu hv, ?_, ?_⟩
    · rw [sum_insert hi, map_add, eu, ev]
    · rw [card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
      exact (card_le_card Finsupp.support_add).trans
        ((card_union_le ..).trans (Nat.add_le_add ku kv))

/-- If all integral generators of bounded size have cheap images, then the
entire rational solution space has cheap images with a linear loss in support. -/
theorem fill_reduce {I J V : Type*} [AddCommGroup V] [Module ℚ V]
    (A : J → V →ₗ[ℚ] ℚ) (P : ℕ → V → Prop)
    (mono : ∀ {D E x}, D ≤ E → P D x → P E x)
    (pivot : ∀ {D c e x y}, Small D c → Small D e → P D x → P D y →
      P (D * D + D * D) (c • x - e • y))
    (m D d k : ℕ) (S : Finset I) (v : I → V) (hs : S.card ≤ m)
    (hv : ∀ i ∈ S, P D (v i))
    (ha : ∀ i ∈ S, ∀ j, Small D (A j (v i)))
    (B : V →ₗ[ℚ] Chain K)
    (cheap : ∀ x, P (budget m D) x → (∀ j, A j x = 0) → Filled d k (B x))
    (f : I → ℚ) (hf : ∀ j, A j (∑ i ∈ S, f i • v i) = 0) :
    Filled d (m*k) (B (∑ i ∈ S, f i • v i)) := by
  obtain ⟨T, w, q, ht, hw, he⟩ := reduce A P mono pivot m D S v hs hv ha
  have h := fill_sum (d := d) (k := k) T (fun i => f i • B (w i)) (fun i hi =>
    scale_fill (cheap _ (hw i hi).1 (hw i hi).2) (f i))
  rw [he f hf, map_smul, map_sum]
  simp only [map_smul]
  obtain ⟨u, hu, eu, ku⟩ := scale_fill h q
  exact ⟨u, hu, eu, ku.trans (Nat.mul_le_mul_right k ((card_le_card ht).trans hs))⟩

/-! ### The three equations of Stable.md -/

/-- Push to the product tests primitivity. `L` and `J` are the exterior
square and the inclusion in the application, and `c = n - 2^(w-1)` in ℤ. -/
def Witness (d : ℕ) (L J : G →* H) (c : ℤ)
    (z : Chain G) (a : Chain (G × G)) (b : Chain H) : Prop :=
  z ∈ Graded G d ∧ a ∈ Graded (G × G) (d+1) ∧ b ∈ Graded H (d+1) ∧
  bd z = 0 ∧
  bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z ∧
  bd b = push L z - (c : ℚ) • push J z

/-- Combined integral mass of the three inputs. -/
def InputMass (D : ℕ) (z : Chain G) (a : Chain (G × G)) (b : Chain H) : Prop :=
  ∃ i j k, i + j + k ≤ D ∧ Mass i z ∧ Mass j a ∧ Mass k b

/-- Initial bound for each input column and each entry in its image.
The three rows use at most `d+2`, `3`, or `1 + |c|` signed copies. -/
def height (d : ℕ) (c : ℤ) := max (d+2) (max 3 (1+c.natAbs))

abbrev Triple (G H : Type) := Chain G × Chain (G × G) × Chain H
abbrev Slots (G H : Type) := Slat G ⊕ Slat (G × G) ⊕ Slat H

private def admissible (d D : ℕ) (x : Triple G H) : Prop :=
  x.1 ∈ Graded G d ∧ x.2.1 ∈ Graded (G × G) (d+1) ∧ x.2.2 ∈ Graded H (d+1) ∧
    InputMass D x.1 x.2.1 x.2.2

private theorem admissible_mono {d D E : ℕ} {x : Triple G H}
    (h : D ≤ E) (hx : admissible d D x) : admissible d E x := by
  obtain ⟨hz, ha, hb, i, j, k, hk, hm⟩ := hx
  exact ⟨hz, ha, hb, i, j, k, hk.trans h, hm⟩

private theorem admissible_pivot {d D : ℕ} {c e : ℚ} {x y : Triple G H}
    (hc : Small D c) (he : Small D e) (hx : admissible d D x) (hy : admissible d D y) :
    admissible d (D * D + D * D) (c • x - e • y) := by
  obtain ⟨hz, ha, hb, i, j, k, hk, hi', hj', hk'⟩ := hx
  obtain ⟨gz, ga, gb, l, m, n, gn, gl', gm', gn'⟩ := hy
  refine ⟨(Graded ..).sub_mem ((Graded ..).smul_mem c hz) ((Graded ..).smul_mem e gz),
    (Graded ..).sub_mem ((Graded ..).smul_mem c ha) ((Graded ..).smul_mem e ga),
    (Graded ..).sub_mem ((Graded ..).smul_mem c hb) ((Graded ..).smul_mem e gb),
    _, _, _, ?_, mass_pivot hc he hi' gl', mass_pivot hc he hj' gm', mass_pivot hc he hk' gn'⟩
  have h := Nat.add_le_add (Nat.mul_le_mul_left D hk) (Nat.mul_le_mul_left D gn)
  simp only [Nat.mul_add] at h
  omega

/-- Coordinates of the three witnessed chain equations. -/
def row (L J : G →* H) (c : ℤ) : Slots G H → Triple G H →ₗ[ℚ] ℚ :=
  let Z : Triple G H →ₗ[ℚ] Chain G := LinearMap.fst ..
  let A : Triple G H →ₗ[ℚ] Chain (G × G) := LinearMap.fst .. ∘ₗ LinearMap.snd ..
  let B : Triple G H →ₗ[ℚ] Chain H := LinearMap.snd .. ∘ₗ LinearMap.snd ..
  Sum.elim (fun t => Finsupp.lapply t ∘ₗ bd ∘ₗ Z) (Sum.elim
    (fun t => Finsupp.lapply t ∘ₗ
      ((push (diag G) - push (MonoidHom.inl G G) - push (MonoidHom.inr G G)) ∘ₗ Z -
        bd ∘ₗ A))
    (fun t => Finsupp.lapply t ∘ₗ ((push L - (c : ℚ) • push J) ∘ₗ Z - bd ∘ₗ B)))

private theorem rows (d : ℕ) (L J : G →* H) (c : ℤ) (x : Triple G H)
    (hz : x.1 ∈ Graded G d) (ha : x.2.1 ∈ Graded (G × G) (d+1))
    (hb : x.2.2 ∈ Graded H (d+1)) :
    (∀ t, row L J c t x = 0) ↔ Witness d L J c x.1 x.2.1 x.2.2 := by
  constructor
  · intro h
    refine ⟨hz, ha, hb, Finsupp.ext (fun t => h (.inl t)), ?_, ?_⟩
    · exact (sub_eq_zero.mp (Finsupp.ext fun t => h (.inr (.inl t)))).symm
    · exact (sub_eq_zero.mp (Finsupp.ext fun t => h (.inr (.inr t)))).symm
  · rintro ⟨_, _, _, h1, h2, h3⟩ (t | t | t)
    all_goals simp only [row, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.sub_apply, LinearMap.smul_apply, Finsupp.lapply_apply,
      h1, h2, h3, sub_self, Finsupp.zero_apply]

private def basis : Slots G H → Triple G H :=
  Sum.elim (fun s => (one s, 0, 0)) (Sum.elim (fun s => (0, one s, 0))
    (fun s => (0, 0, one s)))

private def slots (z : Chain G) (a : Chain (G × G)) (b : Chain H) : Finset (Slots G H) :=
  z.support.disjSum (a.support.disjSum b.support)

private def coeff (z : Chain G) (a : Chain (G × G)) (b : Chain H) : Slots G H → ℚ :=
  Sum.elim z (Sum.elim a b)

omit [Group G] [Group H] in
private theorem basis_sum (z : Chain G) (a : Chain (G × G)) (b : Chain H) :
    ∑ i ∈ slots z a b, coeff z a b i • basis i = (z, a, b) := by
  rw [slots, sum_disjSum, sum_disjSum]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals simp only [basis, coeff, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
    Prod.smul_fst, Prod.smul_snd, Sum.elim_inl, Sum.elim_inr, smul_zero, sum_const_zero,
    add_zero, zero_add]
  all_goals exact (expand _).symm

private theorem basis_admissible {d : ℕ} {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (hz : z ∈ Graded G d) (ha : a ∈ Graded (G × G) (d+1)) (hb : b ∈ Graded H (d+1))
    (c : ℤ) (i : Slots G H) (hi : i ∈ slots z a b) :
    admissible d (height d c) (basis i) := by
  apply admissible_mono (D := 1) (by unfold height; omega)
  rcases i with s | s | s <;>
    simp only [slots, inl_mem_disjSum, inr_mem_disjSum] at hi
  · exact ⟨graded_one hz hi, (Graded ..).zero_mem, (Graded ..).zero_mem,
      1, 0, 0, le_rfl, mass_one s, mass_zero, mass_zero⟩
  · exact ⟨(Graded ..).zero_mem, graded_one ha hi, (Graded ..).zero_mem,
      0, 1, 0, le_rfl, mass_zero, mass_one s, mass_zero⟩
  · exact ⟨(Graded ..).zero_mem, (Graded ..).zero_mem, graded_one hb hi,
      0, 0, 1, le_rfl, mass_zero, mass_zero, mass_one s⟩

private theorem basis_row {d : ℕ} {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (hz : z ∈ Graded G d) (ha : a ∈ Graded (G × G) (d+1)) (hb : b ∈ Graded H (d+1))
    (L J : G →* H) (c : ℤ) (i : Slots G H) (hi : i ∈ slots z a b) (t : Slots G H) :
    Small (height d c) (row L J c t (basis i)) := by
  have h0 (D : ℕ) : Small D 0 := ⟨0, Nat.zero_le _, Int.cast_zero⟩
  have hc : Small c.natAbs (c : ℚ) := ⟨c, le_rfl, rfl⟩
  rcases i with s | s | s <;>
    simp only [slots, inl_mem_disjSum, inr_mem_disjSum] at hi <;>
    rcases t with t | t | t
  all_goals simp only [basis, row, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Finsupp.lapply_apply, map_zero, sub_zero, Finsupp.sub_apply,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply, push_one]
  all_goals try exact h0 _
  · exact smaller (entry_at_degree hz hi t) (by unfold height; omega)
  · exact smaller (difference (difference (one_entry ..) (one_entry ..)) (one_entry ..))
      (by unfold height; omega)
  · exact smaller (difference (one_entry ..) (product hc (one_entry ..)))
      (by unfold height; omega)
  · exact smaller (difference (h0 0) (entry_at_degree ha hi t)) (by unfold height; omega)
  · exact smaller (difference (h0 0) (entry_at_degree hb hi t)) (by unfold height; omega)

/-- Present a witness on its collected support. The constant and linear
parts of every row are bounded independently of the parameter `c`. -/
theorem witness_columns {m d : ℕ} {L J : G →* H} {c : ℤ}
    {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (h : Witness d L J c z a b) (hs : z.support.card + a.support.card + b.support.card ≤ m) :
    ∃ (T : Finset (Slots G H)) (v : Slots G H → Triple G H) (f : Slots G H → ℚ),
      T.card ≤ m ∧ (∑ i ∈ T, f i • v i) = (z, a, b) ∧
      (∀ i ∈ T, (v i).1 ∈ Graded G d ∧ (v i).2.1 ∈ Graded (G × G) (d+1) ∧
        (v i).2.2 ∈ Graded H (d+1)) ∧
      (∀ i ∈ T, ∀ t, Small (height d 1 + height d 0) (row L J 0 t (v i))) ∧
      (∀ i ∈ T, ∀ t, Small (height d 1 + height d 0) ((row L J 1 t - row L J 0 t) (v i))) ∧
      ∀ t, row L J c t (z, a, b) = 0 := by
  have hz := h.1
  have ha := h.2.1
  have hb := h.2.2.1
  have e := basis_row hz ha hb L J
  refine ⟨slots z a b, basis, coeff z a b, ?_, basis_sum .., ?_, ?_, ?_,
    (rows d L J c (z, a, b) hz ha hb).mpr h⟩
  · rwa [slots, card_disjSum, card_disjSum, ← Nat.add_assoc]
  · intro i hi
    have u := basis_admissible hz ha hb 0 i hi
    exact ⟨u.1, u.2.1, u.2.2.1⟩
  · exact fun i hi t => smaller (e 0 i hi t) (Nat.le_add_left ..)
  · exact fun i hi t => difference (e 1 i hi t) (e 0 i hi t)

/-- A circuit has only one relation up to scale on its collected
support. Below we only need this condition for nonzero triples. -/
def Circuit (d : ℕ) (L J : G →* H) (c : ℤ)
    (z : Chain G) (a : Chain (G × G)) (b : Chain H) : Prop :=
  ∀ y u v, Witness d L J c y u v → y.support ⊆ z.support →
    u.support ⊆ a.support → v.support ⊆ b.support →
    ∃ r : ℚ, (y, u, v) = r • (z, a, b)

private def coord : Slots G H → Triple G H →ₗ[ℚ] ℚ :=
  Sum.elim (fun t => Finsupp.lapply t ∘ₗ LinearMap.fst ..) (Sum.elim
    (fun t => Finsupp.lapply t ∘ₗ LinearMap.fst .. ∘ₗ LinearMap.snd ..)
    (fun t => Finsupp.lapply t ∘ₗ LinearMap.snd .. ∘ₗ LinearMap.snd ..))

omit [Group G] [Group H] in
private theorem coord_mem (x : Triple G H) (i : Slots G H) :
    i ∈ slots x.1 x.2.1 x.2.2 ↔ coord i x ≠ 0 := by
  rcases i with t | t | t <;>
    simp [slots, coord, Finsupp.mem_support_iff]

omit [Group G] [Group H] in
private theorem coord_basis (i j : Slots G H) (hne : j ≠ i) :
    coord j (basis i) = 0 := by
  classical
  rcases i with s | s | s <;> rcases j with t | t | t <;>
    simp_all [coord, basis, one, ne_comm]

omit [Group G] [Group H] in
private theorem slots_sub (x y : Triple G H) (hz : y.1.support ⊆ x.1.support)
    (ha : y.2.1.support ⊆ x.2.1.support) (hb : y.2.2.support ⊆ x.2.2.support) :
    slots y.1 y.2.1 y.2.2 ⊆ slots x.1 x.2.1 x.2.2 := by
  rintro (s | s | s) hs
  · exact inl_mem_disjSum.mpr (hz (inl_mem_disjSum.mp hs))
  · exact inr_mem_disjSum.mpr (inl_mem_disjSum.mpr
      (ha (inl_mem_disjSum.mp (inr_mem_disjSum.mp hs))))
  · exact inr_mem_disjSum.mpr (inr_mem_disjSum.mpr
      (hb (inr_mem_disjSum.mp (inr_mem_disjSum.mp hs))))

omit [Group G] [Group H] in
private theorem expand_on (x : Triple G H) (S : Finset (Slots G H))
    (h : slots x.1 x.2.1 x.2.2 ⊆ S) :
    ∑ i ∈ S, coord i x • basis i = x := by
  rw [← sum_subset h (f := fun i => coord i x • basis i) (fun i _ hi => by
    rw [not_ne_iff.mp (mt (coord_mem x i).mpr hi), zero_smul])]
  have e (i : Slots G H) : coord i x = coeff x.1 x.2.1 x.2.2 i := by
    rcases i with t | t | t <;> rfl
  simp only [e]
  exact basis_sum ..

def Generator (m d : ℕ) (L J : G →* H) (c : ℤ) (x : Triple G H) : Prop :=
  Witness d L J c x.1 x.2.1 x.2.2 ∧
  x.1.support.card + x.2.1.support.card + x.2.2.support.card ≤ m ∧
  InputMass (budget m (height d c)) x.1 x.2.1 x.2.2 ∧
  Circuit d L J c x.1 x.2.1 x.2.2

/-- Decompose into at most m integral circuits. Every generator has a
private coordinate, so the reconstruction formula applied to any
subrelation uses at most that generator. -/
theorem decompose_inside {m d : ℕ} {L J : G →* H} {c : ℤ}
    {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (h : Witness d L J c z a b) (hs : z.support.card + a.support.card + b.support.card ≤ m) :
    ∃ (T : Finset (Slots G H)) (w : Slots G H → Triple G H) (f : Slots G H → ℚ),
      T.card ≤ m ∧ (∀ i ∈ T, Generator m d L J c (w i) ∧
          (w i).1.support ⊆ z.support ∧ (w i).2.1.support ⊆ a.support ∧
          (w i).2.2.support ⊆ b.support) ∧
        (z, a, b) = ∑ i ∈ T, f i • w i := by
  classical
  let S := slots z a b
  have hc : S.card ≤ m := by
    unfold S
    rwa [slots, card_disjSum, card_disjSum, ← Nat.add_assoc]
  obtain ⟨T, w, q, ht, hw, hsep, he⟩ :=
    separate (row L J c) (admissible d) admissible_mono admissible_pivot
      m (height d c) S basis hc (basis_admissible h.1 h.2.1 h.2.2.1 c)
      (basis_row h.1 h.2.1 h.2.2.1 L J c) coord (fun _ => True)
      (fun i _ j _ hn => coord_basis i j hn)
  have gen (i) (hi : i ∈ T) : Generator m d L J c (w i) ∧
      (w i).1.support ⊆ z.support ∧ (w i).2.1.support ⊆ a.support ∧
      (w i).2.2.support ⊆ b.support := by
    let x := w i
    have sub : slots x.1 x.2.1 x.2.2 ⊆ S := by
      intro j hj
      by_contra hn
      exact (coord_mem x j).mp hj (hsep i hi j trivial (.inr hn)
        (fun e => hn (e.symm ▸ ht hi)))
    refine ⟨?_, fun _ hs => inl_mem_disjSum.mp (sub (inl_mem_disjSum.mpr hs)),
      fun _ hs => inl_mem_disjSum.mp (inr_mem_disjSum.mp
        (sub (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hs)))),
      fun _ hs => inr_mem_disjSum.mp (inr_mem_disjSum.mp
        (sub (inr_mem_disjSum.mpr (inr_mem_disjSum.mpr hs))))⟩
    obtain ⟨⟨gz, ga, gb, hm⟩, hr⟩ := hw i hi
    refine ⟨((rows d L J c x gz ga gb).mp hr), ?_, hm, ?_⟩
    · have hsize := (card_le_card sub).trans hc
      change x.1.support.card + x.2.1.support.card + x.2.2.support.card ≤ m
      rwa [slots, card_disjSum, card_disjSum, ← Nat.add_assoc] at hsize
    intro y u v hy h1 h2 h3
    let p : Triple G H := (y,u,v)
    have hsub := slots_sub x p h1 h2 h3
    have ep := expand_on p S (hsub.trans sub)
    have recn := he (fun j => coord j p) (by
      rw [ep]
      exact (rows d L J c p hy.1 hy.2.1 hy.2.2.1).mpr hy)
    rw [ep, sum_eq_single_of_mem i hi] at recn
    · exact ⟨q * coord i p, by rw [mul_smul]; exact recn⟩
    · intro j hj hne
      have hzero : coord j p = 0 := by
        by_contra ne
        exact (coord_mem x j).mp (hsub ((coord_mem p j).mpr ne))
          (hsep i hi j trivial (.inl hj) hne)
      rw [hzero, zero_smul]
  let f := coeff z a b
  have eq : ∑ i ∈ S, f i • basis i = (z, a, b) := basis_sum ..
  have recn := he f (by rw [eq]; exact (rows d L J c _ h.1 h.2.1 h.2.2.1).mpr h)
  rw [eq, Finset.smul_sum] at recn
  exact ⟨T, w, fun i => q * f i, (card_le_card ht).trans hc, gen,
    by simpa only [mul_smul] using recn⟩

theorem decompose {m d : ℕ} {L J : G →* H} {c : ℤ}
    {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (h : Witness d L J c z a b) (hs : z.support.card + a.support.card + b.support.card ≤ m) :
    ∃ (T : Finset (Slots G H)) (w : Slots G H → Triple G H) (f : Slots G H → ℚ),
      T.card ≤ m ∧ (∀ i ∈ T, Generator m d L J c (w i)) ∧
        (z, a, b) = ∑ i ∈ T, f i • w i := by
  obtain ⟨T, w, f, ht, hg, he⟩ := decompose_inside h hs
  exact ⟨T, w, f, ht, fun i hi => (hg i hi).1, he⟩

/-- It suffices to fill integral circuits at the original support budget. -/
theorem circuit_bound {m d k : ℕ} (L J : G →* H) (c : ℤ) (target : G →* K)
    (cheap : ∀ z a b, Witness d L J c z a b →
      z.support.card + a.support.card + b.support.card ≤ m →
      InputMass (budget m (height d c)) z a b →
      Circuit d L J c z a b → Filled d k (push target z))
    {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (h : Witness d L J c z a b) (hs : z.support.card + a.support.card + b.support.card ≤ m) :
    Filled d (m*k) (push target z) := by
  obtain ⟨T, w, f, ht, hw, he⟩ := decompose h hs
  have gen (i) (hi : i ∈ T) : Filled d k (push target (w i).1) := by
    obtain ⟨wh, sh, mh, ch⟩ := hw i hi
    exact cheap _ _ _ wh sh mh ch
  let B : Triple G H →ₗ[ℚ] Chain K := push target ∘ₗ LinearMap.fst ..
  have hf := fill_sum (d := d) (k := k) T (fun i => f i • B (w i)) (fun i hi =>
    scale_fill (gen i hi) (f i))
  change Filled d (m*k) (B (z,a,b))
  rw [he, map_sum]
  simp only [map_smul]
  obtain ⟨u, hu, eu, ku⟩ := hf
  exact ⟨u, hu, eu, ku.trans (Nat.mul_le_mul_right k ht)⟩

/-- The rational support bound follows from a bound on integral inputs
with an explicit enlarged budget. The target map can extend the field. -/
theorem support_bound {m d k : ℕ} (L J : G →* H) (c : ℤ) (target : G →* K)
    (cheap : ∀ z a b, Witness d L J c z a b → InputMass (budget m (height d c)) z a b →
      Filled d k (push target z))
    {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (h : Witness d L J c z a b) (hs : z.support.card + a.support.card + b.support.card ≤ m) :
    Filled d (m*k) (push target z) := by
  exact circuit_bound L J c target (fun _ _ _ hw _ hm _ => cheap _ _ _ hw hm) h hs

/-- In particular, an integral mass estimate implies a rational support
estimate. No extension degree appears in the conversion. -/
theorem support_bound_of_mass {m d k : ℕ} (L J : G →* H) (c : ℤ) (target : G →* K)
    (cheap : ∀ z a b, Witness d L J c z a b → InputMass (budget m (height d c)) z a b →
      FilledMass d k (push target z))
    {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (h : Witness d L J c z a b) (hs : z.support.card + a.support.card + b.support.card ≤ m) :
    Filled d (m*k) (push target z) :=
  support_bound L J c target (fun _ _ _ hw hm => filled_of_mass (cheap _ _ _ hw hm)) h hs

/-! ### Recovering bounded integral outputs -/

/-- Combining terms under a group homomorphism cannot increase mass. -/
theorem mass_push {m : ℕ} {z : Chain G} (h : Mass m z) (f : G →* K) :
    Mass m (push f z) := by
  classical
  obtain ⟨x, hx, rfl⟩ := h
  let g := Slat.map f
  refine ⟨x.mapDomain g, le_trans ?_ hx, ofIntegral_mapDomain x g⟩
  let T := (x.mapDomain g).support
  calc
    mass (x.mapDomain g) ≤
        ∑ t ∈ T, ∑ s ∈ x.support, ((Finsupp.single (g s) (x s)) t).natAbs := by
      apply sum_le_sum
      intro t _
      rw [Finsupp.mapDomain_apply, Finsupp.sum]
      exact Int.natAbs_sum_le ..
    _ ≤ mass x := by
      rw [sum_comm]
      apply sum_le_sum
      intro s _
      by_cases hg : g s ∈ T
      · rw [sum_eq_single_of_mem (g s) hg, Finsupp.single_eq_same]
        intro t _ ht
        rw [Finsupp.single_apply, ite_eq_right (Ne.symm ht)]
        rfl
      · rw [sum_eq_zero]
        · exact Nat.zero_le _
        · intro t ht
          rw [Finsupp.single_apply, ite_eq_right (show g s ≠ t by
            rintro rfl
            contradiction)]
          rfl

omit [Group K] in
private theorem mass_neg {m : ℕ} {z : Chain K} (h : Mass m z) : Mass m (-z) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨-u, by simpa only [mass, Finsupp.support_neg, Finsupp.neg_apply, Int.natAbs_neg] using hu,
    map_neg ..⟩

private def output (d D : ℕ) (x : ℚ × Chain K) : Prop :=
  Small D x.1 ∧ x.2 ∈ Graded K (d+1) ∧ Mass D x.2

private theorem output_mono {d D E : ℕ} {x : ℚ × Chain K} (h : D ≤ E)
    (hx : output d D x) : output d E x := by
  obtain ⟨ha, hu, u, hm, he⟩ := hx
  exact ⟨smaller ha h, hu, u, hm.trans h, he⟩

private theorem output_pivot {d D : ℕ} {c e : ℚ} {x y : ℚ × Chain K}
    (hc : Small D c) (he : Small D e) (hx : output d D x) (hy : output d D y) :
    output d (D * D + D * D) (c • x - e • y) :=
  ⟨difference (product hc hx.1) (product he hy.1),
    (Graded ..).sub_mem ((Graded ..).smul_mem c hx.2.1) ((Graded ..).smul_mem e hy.2.1),
    mass_pivot hc he hx.2.2 hy.2.2⟩

private theorem positive_output {d D : ℕ} {x : ℚ × Chain K} {z : Chain K}
    (hx : output d D x) (hn : x.1 ≠ 0) (he : bd x.2 = x.1 • z) :
    FilledMass d D z := by
  obtain ⟨⟨a, _, ha⟩, hg, hm⟩ := hx
  rw [← ha] at hn he
  have hp := Int.natAbs_pos.mpr (Int.cast_ne_zero.mp hn)
  rcases Int.natAbs_eq a with h | h
  · refine ⟨x.2, a.natAbs, hp, hg, ?_, hm⟩
    rwa [h, Int.cast_natCast] at he
  · refine ⟨-x.2, a.natAbs, hp, (Graded ..).neg_mem hg, ?_, mass_neg hm⟩
    rw [h, Int.cast_neg, Int.cast_natCast, neg_smul] at he
    rw [map_neg, he, neg_neg]

/-- Clear denominators without knowing their sizes. Adjoin a target column
to the filling columns and keep a reduced relation with nonzero target
coordinate. This also applies to a filling in any extension field. -/
theorem mass_of_filled {d k m : ℕ} {z : Chain K} (hz : Mass m z) (hf : Filled d k z) :
    FilledMass d (budget (k+1) (max m (d+2))) z := by
  obtain ⟨u, hu, eu, ku⟩ := hf
  let D := max m (d+2)
  let A : Slat K → (ℚ × Chain K) →ₗ[ℚ] ℚ := fun t =>
    Finsupp.lapply t ∘ₗ ((LinearMap.fst ℚ ℚ (Chain K)).smulRight z - bd ∘ₗ LinearMap.snd ..)
  have A_eq (x : ℚ × Chain K) (t : Slat K) : A t x = (x.1 • z - bd x.2) t := rfl
  let S := ({()} : Finset Unit).disjSum u.support
  let v : Unit ⊕ Slat K → ℚ × Chain K := Sum.elim (fun _ => (1, 0)) (fun s => (0, one s))
  let f : Unit ⊕ Slat K → ℚ := Sum.elim (fun _ => 1) u
  have hs : S.card ≤ k+1 := by unfold S; rw [card_disjSum, card_singleton, Nat.add_comm]; omega
  have h0 (r : ℕ) : Small r 0 := ⟨0, Nat.zero_le _, Int.cast_zero⟩
  have h1 : Small 1 1 := ⟨1, le_rfl, Int.cast_one⟩
  have hv (i) (hi : i ∈ S) : output d D (v i) := by
    apply output_mono (D := 1) (by unfold D; omega)
    rcases i with _ | s
    · exact ⟨h1, (Graded ..).zero_mem, 0, by simp [mass], map_zero _⟩
    · exact ⟨h0 1, graded_one hu (inr_mem_disjSum.mp hi), mass_one s⟩
  have ha (i) (hi : i ∈ S) (t : Slat K) : Small D (A t (v i)) := by
    rw [A_eq]
    rcases i with _ | s
    · change Small D (((1 : ℚ) • z - bd (0 : Chain K)) t)
      rw [one_smul, map_zero, sub_zero]
      exact smaller (mass_coord hz t) (le_max_left ..)
    · change Small D (((0 : ℚ) • z - bd (one s)) t)
      rw [zero_smul, Finsupp.sub_apply, Finsupp.zero_apply]
      exact smaller (difference (h0 0) (entry_at_degree hu (inr_mem_disjSum.mp hi) t))
        (by unfold D; omega)
  have hsum : ∑ i ∈ S, f i • v i = (1, u) := by
    unfold S
    rw [sum_disjSum, sum_singleton]
    apply Prod.ext
    · simp [f, v, Prod.fst_sum]
    · simp only [f, v, Sum.elim_inl, Sum.elim_inr, Prod.snd_add, Prod.snd_sum,
        Prod.smul_snd, smul_zero, zero_add]
      exact (expand u).symm
  have hker : ∀ t, A t (∑ i ∈ S, f i • v i) = 0 := by
    intro t
    rw [hsum, A_eq]
    simp only [one_smul, eu, sub_self, Finsupp.zero_apply]
  obtain ⟨T, w, q, _, hw, he⟩ :=
    reduce A (output d) output_mono output_pivot (k+1) D S v hs hv ha
  have h := he f hker
  rw [hsum] at h
  have hn : ∃ i ∈ T, (w i).1 ≠ 0 := by
    by_contra! hzero
    have e := congrArg Prod.fst h
    rw [Prod.smul_fst, Prod.fst_sum, sum_eq_zero, smul_zero] at e
    · exact one_ne_zero e
    · intro i hi
      rw [Prod.smul_fst, hzero i hi, smul_zero]
  obtain ⟨i, hi, hne⟩ := hn
  apply positive_output (hw i hi).1 hne
  exact (sub_eq_zero.mp (Finsupp.ext (fun t => (hw i hi).2 t))).symm

/-- A support estimate at budget `m` yields a mass estimate at the same
input budget. Together with `support_bound_of_mass`, this transfers
uniform boundedness in either direction, without preserving growth rates. -/
theorem mass_bound_of_support {m d k : ℕ} (L J : G →* H) (c : ℤ) (target : G →* K)
    (cheap : ∀ z a b, Witness d L J c z a b →
      z.support.card + a.support.card + b.support.card ≤ m → Filled d k (push target z))
    {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (h : Witness d L J c z a b) (hm : InputMass m z a b) :
    FilledMass d (budget (k+1) (max m (d+2))) (push target z) := by
  obtain ⟨i, j, l, hs, hz, ha, hb⟩ := hm
  have hzm : Mass m z := by
    obtain ⟨u, hu, he⟩ := hz
    exact ⟨u, by omega, he⟩
  apply mass_of_filled (mass_push hzm target)
  exact cheap _ _ _ h ((Nat.add_le_add (Nat.add_le_add (mass_card hz)
    (mass_card ha)) (mass_card hb)).trans hs)

end Chains

/-- Uniform boundedness for every input budget is equivalent for the two
costs. The index may range over finite fields with chosen algebraic
closures. Only the degree and the scalar must be fixed across the family. -/
theorem uniform_iff {I : Type*} {G H K : I → Type}
    [∀ i, Group (G i)] [∀ i, Group (H i)] [∀ i, Group (K i)]
    (d : ℕ) (c : ℤ) (L J : ∀ i, G i →* H i) (target : ∀ i, G i →* K i) :
    (∀ m : ℕ, ∃ k : ℕ, ∀ i z a b, Witness d (L i) (J i) c z a b →
      z.support.card + a.support.card + b.support.card ≤ m → Filled d k (push (target i) z)) ↔
    (∀ m : ℕ, ∃ k : ℕ, ∀ i z a b, Witness d (L i) (J i) c z a b →
      InputMass m z a b → FilledMass d k (push (target i) z)) := by
  constructor
  · intro h m
    obtain ⟨k, hk⟩ := h m
    exact ⟨budget (k+1) (max m (d+2)), fun i _ _ _ =>
      mass_bound_of_support (L i) (J i) c (target i) (hk i)⟩
  · intro h m
    obtain ⟨k, hk⟩ := h (budget m (height d c))
    exact ⟨m*k, fun i _ _ _ =>
      support_bound_of_mass (L i) (J i) c (target i) (hk i)⟩

#print axioms separate
#print axioms reduce
#print axioms boundary_entry
#print axioms mass_card
#print axioms filled_of_mass
#print axioms fill_reduce
#print axioms witness_columns
#print axioms decompose_inside
#print axioms decompose
#print axioms circuit_bound
#print axioms support_bound
#print axioms support_bound_of_mass
#print axioms mass_push
#print axioms mass_of_filled
#print axioms mass_bound_of_support
#print axioms uniform_iff

end SixPoint.Elimination
