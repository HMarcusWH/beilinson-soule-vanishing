module

public import BeilinsonSoule.LinearGrowth

/-!
Geodesic rays and a repeated pair of normalized tails. This is the
one-pair version of the horofunction argument for groups of linear growth.
-/

@[expose] public section

namespace BeilinsonSoule.Growth

open Finset

variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

theorem concat {i j : ℕ} {a b : G} (h : a ∈ words S i) (k : b ∈ words S j) :
    a*b ∈ words S (i+j) := by
  rw [← words_add]
  exact mem_times.mpr ⟨_, h, _, k, rfl⟩

theorem word_inv (sym : ∀ s ∈ S, s⁻¹ ∈ S) (n : ℕ) {g : G} (h : g ∈ words S n) :
    g⁻¹ ∈ words S n := by
  induction n generalizing g with
  | zero =>
    have e : g = 1 := mem_singleton.mp h
    rwa [e, inv_one, ← e]
  | succ n ih =>
    obtain ⟨x, hx, s, hs, rfl⟩ := mem_times.mp h
    rw [words_left, mul_inv_rev]
    exact mem_times.mpr ⟨_, sym _ hs, _, ih hx, rfl⟩

/-- Choose one index for unboundedly many horizons. -/
theorem often {I : Type*} (T : Finset I) (P : I → ℕ → Prop)
    (all : ∀ r : ℕ, ∃ i ∈ T, ∃ n ≥ r, P i n) :
    ∃ i ∈ T, ∀ r : ℕ, ∃ n ≥ r, P i n := by
  classical
  induction T using Finset.induction_on with
  | empty => obtain ⟨_, h, _⟩ := all 0; exact (notMem_empty _ h).elim
  | @insert i T _ ih =>
    by_cases h : ∀ r : ℕ, ∃ n ≥ r, P i n
    · exact ⟨i, mem_insert_self _ _, h⟩
    · have h' : ∃ r : ℕ, ¬ ∃ n ≥ r, P i n := Classical.not_forall.mp h
      obtain ⟨r, hr⟩ := h'
      have sub : ∀ t : ℕ, ∃ a ∈ T, ∃ n ≥ t, P a n := by
        intro t
        obtain ⟨a, ha, n, hn, e⟩ := all (max r t)
        rcases mem_insert.mp ha with rfl | m
        · exact (hr ⟨n, by omega, e⟩).elim
        · exact ⟨a, m, n, by omega, e⟩
      obtain ⟨a, ha, q⟩ := ih sub
      exact ⟨a, mem_insert_of_mem ha, q⟩

def Long (S : Finset G) (i : ℕ) (g : G) :=
  ∀ r : ℕ, ∃ n ≥ r, ∃ y ∈ words S (n+1), g*y ∉ words S (i+n)

theorem long_next {i : ℕ} {g : G} (h : Long S i g) :
    ∃ s ∈ S, Long S (i+1) (g*s) := by
  apply often S (fun s n => ∃ y ∈ words S (n+1), g*s*y ∉ words S (i+1+n))
  intro r
  obtain ⟨n, hn, y, hy, q⟩ := h (r+1)
  cases n with
  | zero => omega
  | succ n =>
    rw [words_left] at hy
    obtain ⟨s, hs, z, hz, rfl⟩ := mem_times.mp hy
    exact ⟨s, hs, n, by omega, z, hz, by rw [mul_assoc, Nat.add_right_comm]; exact q⟩

/-- A ray represented by its successive vertices. -/
structure Ray (S : Finset G) (x : ℕ → G) : Prop where
  start : x 0 = 1
  step : ∀ i, ∃ s ∈ S, x (i+1) = x i * s
  exactLength : ∀ i d, x i ∈ words S d → i ≤ d

theorem ray (p : 1 ∈ S) (unbounded : ∀ i, ∃ g ∈ words S (i+1), g ∉ words S i) :
    ∃ x : ℕ → G, Ray S x := by
  have h : Long S 0 1 := by
    intro r
    obtain ⟨g, hg, q⟩ := unbounded r
    exact ⟨r, le_rfl, _, hg, by simpa⟩
  let next := fun i (z : {g // Long S i g}) => long_next z.property
  let z : (i : ℕ) → {g // Long S i g} := Nat.rec (motive := fun i => {g // Long S i g})
    ⟨1, h⟩ (fun i a => ⟨a.val * (next i a).choose, (next i a).choose_spec.2⟩)
  refine ⟨fun i => (z i).val, rfl, ?_, ?_⟩
  · intro i
    exact ⟨_, (next i (z i)).choose_spec.1, rfl⟩
  · intro i d w
    by_contra no
    obtain ⟨n, _, y, hy, q⟩ := (z i).property 0
    exact q (words_mono p (by omega : d+(n+1) ≤ i+n) (concat w hy))

variable {x : ℕ → G}

theorem Ray.piece (r : Ray S x) (i j : ℕ) : (x i)⁻¹ * x (i+j) ∈ words S j := by
  induction j with
  | zero => simp [words]
  | succ j ih =>
    obtain ⟨s, hs, e⟩ := r.step (i+j)
    change (x i)⁻¹ * x (i+j+1) ∈ words S (j+1)
    rw [e, ← mul_assoc, words_succ]
    exact mem_times.mpr ⟨_, ih, s, hs, rfl⟩

theorem Ray.vertex (r : Ray S x) (i : ℕ) : x i ∈ words S i := by
  simpa [r.start] using r.piece 0 i

theorem Ray.sphere (r : Ray S x) (i j : ℕ) :
    (x i)⁻¹ * x (i+(j+1)) ∈ words S (j+1) \ words S j := by
  refine mem_sdiff.mpr ⟨r.piece i _, ?_⟩
  intro h
  have w := concat (r.vertex i) h
  rw [mul_inv_cancel_left] at w
  have := r.exactLength _ _ w
  omega

theorem small_spheres (p : 1 ∈ S) (lin : LinearGrowth S) :
    ∃ b, ∀ t, ∃ n ≥ t, (words S (n+1) \ words S n).card ≤ b := by
  obtain ⟨a, b, bound⟩ := lin
  refine ⟨b, ?_⟩
  intro t
  by_contra no
  have grow : ∀ i, i*(b+1) ≤ (words S (t+i)).card := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h : b < (words S (t+i+1) \ words S (t+i)).card :=
        Nat.lt_of_not_ge (fun e => no ⟨t+i, by omega, e⟩)
      rw [card_sdiff_of_subset (words_mono p (Nat.le_succ _))] at h
      change i.succ*(b+1) ≤ (words S (t+i).succ).card
      rw [Nat.succ_mul]
      omega
  have u := (grow (a+t*b+1)).trans (bound _)
  rw [Nat.mul_succ, Nat.add_mul t] at u
  omega

/-- Two distinct tails agree after normalization at arbitrarily distant points. -/
theorem recurrent (p : 1 ∈ S) (lin : LinearGrowth S) (r : Ray S x) :
    ∃ i j : ℕ, i < j ∧ ∀ t, ∃ n ≥ t, (x i)⁻¹ * x (i+n) = (x j)⁻¹ * x (j+n) := by
  obtain ⟨b, spheres⟩ := small_spheres p lin
  let T := range (b+1)
  let P := fun (ij : ℕ × ℕ) n => ij.1 < ij.2 ∧
    (x ij.1)⁻¹*x (ij.1+n) = (x ij.2)⁻¹*x (ij.2+n)
  have hits : ∀ t, ∃ ij ∈ T ×ˢ T, ∃ n ≥ t, P ij n := by
    intro t
    obtain ⟨m, hm, size⟩ := spheres t
    have low : (words S (m+1) \ words S m).card < T.card := by
      rw [show T = range (b+1) from rfl, card_range]
      omega
    obtain ⟨i, hi, j, hj, ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (f := fun a => (x a)⁻¹ * x (a+(m+1))) low (fun i _ => r.sphere i m)
    rcases Nat.lt_or_gt_of_ne ne with a | a
    · exact ⟨(i,j), mem_product.mpr ⟨hi,hj⟩, m+1, by omega, a, e⟩
    · exact ⟨(j,i), mem_product.mpr ⟨hj,hi⟩, m+1, by omega, a, e.symm⟩
  obtain ⟨⟨i,j⟩, _, h⟩ := often _ P hits
  obtain ⟨_, _, a, _⟩ := h 0
  refine ⟨i, j, a, fun t => ?_⟩
  obtain ⟨n, hn, _, e⟩ := h t
  exact ⟨n, hn, e⟩

end BeilinsonSoule.Growth
