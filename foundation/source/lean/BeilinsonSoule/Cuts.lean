module

public import BeilinsonSoule.Marked
public import Mathlib.Data.Fintype.Card

/-!
Sharp support bounds for the restricted marked correction.

A row is one private or regular coordinate. Its orientation and nonzero
rescalings have no effect on a vanishing test. Any family of rows that
detects every allowed correction needs at least 3d members, where the
singletons and masks of size 2d+1 have prescribed zero vertical coefficient.
This applies in particular to the support of a separating linear functional.
-/

@[expose] public section

namespace BeilinsonSoule.Cuts

open Cube Marked

variable {ι : Type*} [DecidableEq ι]

def height (t : Finset ι) := 3 * (t.card / 2)

def inner (s : Finset ι) (i : ι) :=
  3 * (s.card / 2) - if i ∈ s then 2 else 1

def side (a x : ℕ) : ℚ := if x ≤ a then 1 else 0

def vert (a : ℕ) (t : Finset ι) := side a (height t) - singles t

def coeff (a : ℕ) (t : Finset ι) (i : ι) :=
  side a (inner (Cube.flip t i) i) - atZero (Cube.flip t i) - vert a t

def layer (a : ℕ) : Chain ι :=
  f ι + correction (coeff a) (vert a)

theorem private_layer (a : ℕ) (t : Finset ι) (i : ι) :
    privateRow (layer a) t i = side a (height t) - side a (inner (Cube.flip t i) i) := by
  simp only [privateRow, layer, f, correction, change, vertical, cones, coeff, vert,
    Prod.snd_add, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
  abel

theorem regular_layer (a : ℕ) (s : Finset ι) (i j : ι) :
    regular (layer a) s i j = side a (inner s i) - side a (inner s j) := by
  simp only [regular, layer, f, correction, change, vertical, coeff,
    Prod.fst_add, Pi.add_apply, Pi.zero_apply, flip_twice]
  abel

omit [DecidableEq ι] in
theorem vert_zero {a d : ℕ} (h : a < 3*d) (t : Finset ι)
    (ht : t.card = 1 ∨ t.card = 2*d+1) : vert a t = 0 := by
  rcases ht with H | H
  · simp [vert, height, singles, H, side]
  · have h₁ : t.card ≠ 1 := by omega
    have h₂ : ¬ height t ≤ a := by unfold height; omega
    simp [vert, singles, h₁, side, h₂]

theorem coeff_zero (a : ℕ) (t : Finset ι) (i : ι) (h : Cube.flip t i = ∅) :
    coeff a t i = 0 := by
  have ht : t = {i} := by
    have hh := congrArg (fun s => Cube.flip s i) h
    simpa [show Cube.flip ∅ i = {i} by simp [Cube.flip]] using hh
  rw [coeff, h, ht]
  simp [inner, vert, height, singles, side, atZero]

theorem adjacent (t : Finset ι) (i : ι) (ho : odd t) :
    height t ≤ inner (Cube.flip t i) i + 1 ∧ inner (Cube.flip t i) i ≤ height t + 1 := by
  unfold odd at ho
  unfold height inner
  by_cases hi : i ∈ t
  · rw [ite_eq_right (by simp [hi]), Cube.flip, ite_eq_left hi, Finset.card_erase_of_mem hi]
    omega
  · rw [ite_eq_left (by simp [hi]), Cube.flip, ite_eq_right hi, Finset.card_insert_of_notMem hi]
    omega

theorem one_cut {x y a b : ℕ} (lo : x ≤ y+1) (hi : y ≤ x+1)
    (ha : side a x - side a y ≠ 0) (hb : side b x - side b y ≠ 0) : a = b := by
  have aux {k : ℕ} (h : side k x - side k y ≠ 0) :
      (x ≤ k ∧ k < y) ∨ (y ≤ k ∧ k < x) := by
    by_cases hx : x ≤ k <;> by_cases hy : y ≤ k <;>
      (first | omega | simp [side, hx, hy] at h)
  have h₁ := aux ha
  have h₂ := aux hb
  omega

/-- A test is allowed to be any one of the oriented incidence rows. -/
def IsRow (r : Chain ι → ℚ) : Prop :=
  (∃ (t : Finset ι) (i : ι), odd t ∧ ∀ z, r z = privateRow z t i) ∨
  (∃ (s : Finset ι) (i j : ι), ¬ odd s ∧ ∀ z, r z = regular z s i j)

theorem disjoint {r : Chain ι → ℚ} (h : IsRow r) {a b : ℕ}
    (ha : r (layer a) ≠ 0) (hb : r (layer b) ≠ 0) : a = b := by
  rcases h with ⟨t,i,ho,hr⟩ | ⟨s,i,j,_,hr⟩
  · rw [hr, private_layer] at ha hb
    exact one_cut (adjacent t i ho).1 (adjacent t i ho).2 ha hb
  · rw [hr, regular_layer] at ha hb
    refine one_cut ?_ ?_ ha hb <;> unfold inner <;> split <;> split <;> omega

/-- The selected coordinates detect every allowed correction. Only existing
change columns are used. The vertical coefficients are zero on both ends. -/
def Detects {ρ : Type*} (d : ℕ) (S : Finset ρ) (r : ρ → Chain ι → ℚ) : Prop :=
  ∀ (c : Coeff ι) (v : Finset ι → ℚ), (∀ t i, Cube.flip t i = ∅ → c t i = 0) →
    (∀ t : Finset ι, t.card = 1 ∨ t.card = 2*d+1 → v t = 0) →
    ∃ k ∈ S, r k (f ι + correction c v) ≠ 0

theorem lower {ρ : Type*} {d : ℕ} (S : Finset ρ) (r : ρ → Chain ι → ℚ)
    (rows : ∀ k ∈ S, IsRow (r k)) (det : Detects d S r) : 3*d ≤ S.card := by
  classical
  have pick : ∀ a : Fin (3*d), ∃ k ∈ S, r k (layer a.val) ≠ 0 :=
    fun a => det _ _ (coeff_zero a.val) (vert_zero a.isLt)
  choose g hg hn using pick
  have inj : Function.Injective g := by
    intro a b hab
    apply Fin.ext
    have hh := hn a
    rw [hab] at hh
    exact disjoint (rows _ (hg b)) hh (hn b)
  have sub : Finset.univ.image g ⊆ S := by
    intro k hk
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hk
    exact hg a
  simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card sub

theorem compare_cut (c : Coeff ι) (v : Finset ι → ℚ) (s : Finset ι) (i j : ι) :
    compareRows (f ι + correction c v) s i j =
      (singles (Cube.flip s i) + v (Cube.flip s i)) - (singles (Cube.flip s j) + v (Cube.flip s j)) := by
  rw [compare_forget]
  simp only [forget, correction, change, vertical, f, cones, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, Pi.neg_apply, Pi.zero_apply, flip_twice]
  abel

/-- Each pair of additional elements costs exactly one regular test and
two private tests. A family attaining the bound is built by induction. -/
theorem path {d : ℕ} (u : Finset ι) (hu : u.card = 2*d+1) :
    ∃ S : Finset (Chain ι → ℚ), S.card ≤ 3*d ∧ (∀ r ∈ S, IsRow r) ∧
      ∀ (c : Coeff ι) (v : Finset ι → ℚ), (∀ t : Finset ι, t.card = 1 → v t = 0) →
      (∀ r ∈ S, r (f ι + correction c v) = 0) → singles u + v u = 1 := by
  classical
  induction d generalizing u with
  | zero =>
    refine ⟨∅, by simp, by simp, ?_⟩
    intro c v hv _
    have h : u.card = 1 := by omega
    simp [singles, h, hv u h]
  | succ d ih =>
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < u.card by omega)
    let s := u.erase j
    have hs : s.card = 2*d+2 := by
      rw [show s = u.erase j from rfl, Finset.card_erase_of_mem hj]
      omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    let t := s.erase i
    have ht : t.card = 2*d+1 := by
      rw [show t = s.erase i from rfl, Finset.card_erase_of_mem hi]
      omega
    have fi : Cube.flip s i = t := by simp [Cube.flip, hi, t]
    have fj : Cube.flip s j = u := by simp [Cube.flip, s, Finset.insert_erase hj]
    obtain ⟨S, hsize, hrow, hpath⟩ := ih t ht
    let a := fun z : Chain ι => regular z s i j
    let b := fun z : Chain ι => privateRow z t i
    let e := fun z : Chain ι => privateRow z u j
    refine ⟨insert a (insert b (insert e S)), ?_, ?_, ?_⟩
    · have h₁ := Finset.card_insert_le a (insert b (insert e S))
      have h₂ := Finset.card_insert_le b (insert e S)
      have h₃ := Finset.card_insert_le e S
      omega
    · intro r hr
      simp only [Finset.mem_insert] at hr
      rcases hr with rfl | rfl | rfl | h
      · exact Or.inr ⟨s,i,j,by unfold odd; omega,fun _ => rfl⟩
      · exact Or.inl ⟨t,i,by unfold odd; omega,fun _ => rfl⟩
      · exact Or.inl ⟨u,j,by unfold odd; omega,fun _ => rfl⟩
      · exact hrow r h
    · intro c v hv he
      simp only [Finset.forall_mem_insert] at he
      dsimp only [a,b,e] at he
      have h₁ := hpath c v hv he.2.2.2
      have h₂ := compare_cut c v s i j
      rw [compareRows, fi, fj, he.1, he.2.1, he.2.2.1, h₁] at h₂
      exact (sub_eq_zero.mp (by simpa using h₂.symm :
        1 - (singles u + v u) = 0)).symm

theorem sharp {d : ℕ} (hd : 0 < d) (u : Finset ι) (hu : u.card = 2*d+1) :
    ∃ S : Finset (Chain ι → ℚ), S.card = 3*d ∧ (∀ r ∈ S, IsRow r) ∧ Detects d S id := by
  classical
  obtain ⟨S, hsize, hrow, hpath⟩ := path u hu
  have det : Detects d S id := by
    intro c v _ hv
    by_contra h
    have h₀ : ∀ r ∈ S, r (f ι + correction c v) = 0 := by
      intro r hr
      by_contra hne
      exact h ⟨r, hr, hne⟩
    have H := hpath c v (fun t ht => hv t (.inl ht)) h₀
    have hne : u.card ≠ 1 := by omega
    simp [singles, hne, hv u (.inr hu)] at H
  exact ⟨S, le_antisymm hsize (lower S id hrow det), hrow, det⟩

end BeilinsonSoule.Cuts

#print axioms BeilinsonSoule.Cuts.lower
#print axioms BeilinsonSoule.Cuts.sharp
