module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Commuting flips and signed complete triples.  The edge labels are arbitrary
elements of an additive commutative group. The geometric input is the pattern
of deletion and switch rows specified in the two hypotheses of `fill`.
-/

@[expose] public section

namespace BeilinsonSoule.Cube

variable {ι A : Type*} [DecidableEq ι] [AddCommGroup A]

/-- A mask is a finite set of row indices. -/
def flip (s : Finset ι) (i : ι) : Finset ι :=
  if i ∈ s then s.erase i else insert i s

@[simp] theorem mem_flip (s : Finset ι) (i : ι) : i ∈ flip s i ↔ i ∉ s := by
  by_cases h : i ∈ s <;> simp [flip, h]

theorem mem_flip_ne {i j : ι} (h : i ≠ j) (s : Finset ι) :
    i ∈ flip s j ↔ i ∈ s := by
  by_cases hj : j ∈ s <;> simp [flip, hj, h]

@[simp] theorem flip_twice (s : Finset ι) (i : ι) : flip (flip s i) i = s := by
  by_cases h : i ∈ s
  · simp [flip, h, Finset.insert_erase h]
  · simp [flip, h, Finset.erase_insert h]

theorem flip_comm (s : Finset ι) (i j : ι) :
    flip (flip s i) j = flip (flip s j) i := by
  by_cases h : i = j
  · rw [h]
  ext k
  by_cases hi : k = i
  · subst k
    simp [mem_flip_ne h]
  by_cases hj : k = j
  · subst k
    simp [mem_flip_ne hi]
  simp [mem_flip_ne hi, mem_flip_ne hj]

def odd (s : Finset ι) : Prop := s.card % 2 = 1

instance (s : Finset ι) : Decidable (odd s) := inferInstanceAs (Decidable (s.card % 2 = 1))

@[simp] theorem odd_flip (s : Finset ι) (i : ι) : odd (flip s i) ↔ ¬ odd s := by
  unfold odd
  by_cases h : i ∈ s
  · have hp := Finset.card_pos.mpr ⟨i, h⟩
    rw [flip, ite_eq_left h, Finset.card_erase_of_mem h]
    omega
  · rw [flip, ite_eq_right h, Finset.card_insert_of_notMem h]
    omega

/-- Integrate consistently in finitely many coordinate directions.
The primitive on both new layers is fixed by its values on the lower layer. -/
theorem integrateOn (a : Finset ι → ι → A)
    (rev : ∀ s i, a (flip s i) i = -a s i)
    (sq : ∀ s i j, a s i + a (flip s i) j = a s j + a (flip s j) i)
    (dirs : Finset ι) :
    ∃ g : Finset ι → A, g ∅ = 0 ∧
      ∀ s, ∀ i ∈ dirs, g (flip s i) = g s + a s i := by
  induction dirs using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, rfl, by simp⟩
  | @insert j dirs hj ih =>
    obtain ⟨g, h0, dg⟩ := ih
    refine ⟨fun s => if j ∈ s then g (flip s j) - a s j else g s, by simp [h0], ?_⟩
    intro s i hi
    rcases Finset.mem_insert.mp hi with rfl | hin
    · by_cases h : i ∈ s <;> simp [h, rev]
    · have hji : j ≠ i := fun e => hj (e.symm ▸ hin)
      by_cases h : j ∈ s
      · simp only [mem_flip_ne hji, ite_eq_left h, flip_comm s i j, dg _ i hin]
        calc
          _ = g (flip s j) + (a s j + a (flip s j) i) - a s j - a (flip s i) j := by abel
          _ = _ := by rw [← sq s i j]; abel
      · simp [mem_flip_ne hji, h, dg _ i hin]

/-- Coefficients use the prefactor (-1)^(i+j-1) when i < j.
Extension to the reverse order is skew, and zero on the diagonal. -/
def Closed (b : Finset ι → ι → ι → A) : Prop :=
  (∀ t, odd t → ∀ i j k, b t i j + b t j k = b t i k) ∧
  (∀ t, odd t → ∀ i j, b (flip (flip t i) j) i j = -b t i j)

/-- Coordinate form of the sum of alternating deletions of pentads. -/
def boundary (w : Finset ι → A) (t : Finset ι) (i j : ι) : A :=
  w (flip t i) - w (flip t j)

theorem closed_boundary (w : Finset ι → A) : Closed (boundary w) := by
  constructor
  · intro t _ i j k
    unfold boundary
    abel
  · intro t _ i j
    unfold boundary
    rw [flip_comm (flip t i) j i, flip_twice, flip_twice]
    abel

theorem fill [Fintype ι] (o : ι) (b : Finset ι → ι → ι → A) (hb : Closed b) :
    ∃ w : Finset ι → A, w ∅ = 0 ∧
      ∀ t, odd t → ∀ i j, b t i j = boundary w t i j := by
  let h (t : Finset ι) (i : ι) := b t i o
  have diff : ∀ t, odd t → ∀ i j, h t i - h t j = b t i j := by
    intro t ht i j
    exact sub_eq_of_eq_add (hb.1 t ht i j o).symm
  let a (s : Finset ι) (i : ι) := if odd s then h s i else -h (flip s i) i
  have rev : ∀ s i, a (flip s i) i = -a s i := by
    intro s i
    by_cases hs : odd s <;> simp [a, hs]
  have sq : ∀ s i j, a s i + a (flip s i) j = a s j + a (flip s j) i := by
    intro s i j
    by_cases hs : odd s
    · have hs' : odd (flip (flip s i) j) := by simp [hs]
      have e := hb.2 s hs i j
      rw [← diff _ hs', ← diff _ hs] at e
      simp only [a, ite_eq_left hs, odd_flip, ite_eq_right (not_not.mpr hs), flip_comm s j i]
      calc
        _ = h s j - h (flip (flip s i) j) i +
            ((h s i - h s j) + (h (flip (flip s i) j) i - h (flip (flip s i) j) j)) := by abel
        _ = _ := by rw [e]; abel
    · have hi : odd (flip s i) := (odd_flip _ _).mpr hs
      have hj : odd (flip s j) := (odd_flip _ _).mpr hs
      have e := hb.2 _ hi i j
      rw [flip_twice, ← diff _ hj, ← diff _ hi] at e
      simp only [a, ite_eq_right hs, ite_eq_left hi, ite_eq_left hj]
      calc
        _ = -(h (flip s i) i - h (flip s i) j) := by abel
        _ = _ := by rw [← e]; abel
  obtain ⟨g, h0, dg⟩ := integrateOn a rev sq Finset.univ
  refine ⟨g, h0, ?_⟩
  intro t ht i j
  rw [← diff t ht i j, boundary, dg t i (Finset.mem_univ _), dg t j (Finset.mem_univ _)]
  simp only [a, ite_eq_left ht]
  abel


/-- Local potentials on the directions at each odd mask. -/
def localDiff (h : Finset ι → ι → A) (s : Finset ι) (i j : ι) := h s i - h s j

/-- All switch equations except the faces meeting the missing vertex. -/
def Punctured (h : Finset ι → ι → A) : Prop :=
  ∀ s, odd s → ∀ i j, flip s i ≠ ∅ → flip s j ≠ ∅ →
    localDiff h (flip (flip s i) j) i j = -localDiff h s i j

def jump (h : Finset ι → ι → A) (i j : ι) := h {i} j - h {j} i

theorem flip_empty_iff (s : Finset ι) (i : ι) : flip s i = ∅ ↔ s = {i} := by
  constructor
  · intro h
    rw [← flip_twice s i, h]
    simp [flip]
  · rintro rfl
    simp [flip]

private theorem around (h : Finset ι → ι → A) (hp : Punctured h)
    (i j k : ι) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    localDiff h {i,j,k} j k = -localDiff h {i} j k := by
  have hh := hp {i} (by simp [odd]) j k
    (by simpa [flip_empty_iff] using a) (by simpa [flip_empty_iff] using b)
  have e : flip (flip {i} j) k = {i,j,k} := by
    simp [flip, Ne.symm a, Ne.symm b, Ne.symm c]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rwa [e] at hh

/-- The missing link is a simplex. Its triangle equations follow from
the three squares opposite the missing vertex of each three-dimensional face. -/
theorem jump_add (h : Finset ι → ι → A) (hp : Punctured h) (i j k : ι) :
    jump h i j + jump h j k = jump h i k := by
  by_cases a : i = j
  · subst j; simp [jump]
  by_cases b : i = k
  · subst k; unfold jump; abel
  by_cases c : j = k
  · subst k; simp [jump]
  have hi := around h hp i j k a b c
  have hj := around h hp j i k (Ne.symm a) c b
  have hk := around h hp k i j (Ne.symm b) (Ne.symm c) a
  have ej : ({j,i,k} : Finset ι) = {i,j,k} := by ext x; simp; tauto
  have ek : ({k,i,j} : Finset ι) = {i,j,k} := by ext x; simp; tauto
  rw [ej] at hj
  rw [ek] at hk
  apply sub_eq_zero.mp
  calc
    _ = -(-localDiff h {i} j k) + (-localDiff h {j} i k) - (-localDiff h {k} i j) := by
      unfold jump localDiff
      abel
    _ = 0 := by
      rw [← hi, ← hj, ← hk]
      unfold localDiff
      abel

def extend (o : ι) (h : Finset ι → ι → A) (s : Finset ι) (i : ι) :=
  if flip s i = ∅ then jump h i o else h s i

theorem extend_closed (o : ι) (h : Finset ι → ι → A) (hp : Punctured h) :
    Closed (localDiff (extend o h)) := by
  constructor
  · intro t _ i j k
    unfold localDiff
    abel
  intro t ht i j
  by_cases e : i = j
  · subst j; simp [localDiff]
  have link : ∀ a b, a ≠ b →
      localDiff (extend o h) {b} a b = -localDiff (extend o h) {a} a b := by
    intro a b hab
    have z := jump_add h hp a b o
    simp only [localDiff, extend, flip_empty_iff, Finset.singleton_inj, hab, Ne.symm hab,
      ↓reduceIte]
    rw [← z]
    unfold jump
    abel
  by_cases hi : flip t i = ∅
  · have he := (flip_empty_iff _ _).mp hi
    rw [hi, he, show flip ∅ j = {j} by simp [flip]]
    exact link i j e
  by_cases hj : flip t j = ∅
  · have he := (flip_empty_iff _ _).mp hj
    rw [flip_comm t i j, hj, he, show flip ∅ i = {i} by simp [flip]]
    have eq := link j i (Ne.symm e)
    unfold localDiff at *
    rw [← neg_sub (extend o h {i} j) (extend o h {i} i), eq]
    abel
  have hi' : flip (flip (flip t i) j) i ≠ ∅ := by
    rw [flip_comm (flip t i) j i, flip_twice]
    exact hj
  have hj' : flip (flip (flip t i) j) j ≠ ∅ := by rw [flip_twice]; exact hi
  simpa only [localDiff, extend, ite_eq_right hi, ite_eq_right hj,
    ite_eq_right hi', ite_eq_right hj'] using hp t ht i j hi hj

/-- Fill all rows except those shared with the old pentad. This is
the step that allows a finite sequence of attachments to be removed. -/
theorem fill_punctured [Fintype ι] (o : ι) (h : Finset ι → ι → A)
    (hp : Punctured h) :
    ∃ w : Finset ι → A, w ∅ = 0 ∧ ∀ t, odd t → ∀ i j,
      flip t i ≠ ∅ → flip t j ≠ ∅ → localDiff h t i j = boundary w t i j := by
  obtain ⟨w, h0, hw⟩ := fill o _ (extend_closed o h hp)
  refine ⟨w, h0, ?_⟩
  intro t ht i j hi hj
  simpa only [localDiff, extend, ite_eq_right hi, ite_eq_right hj] using hw t ht i j


/-- Only indices pointing to a nonempty mask occur in a fresh row. -/
def Live (t : Finset ι) (i : ι) : Prop := flip t i ≠ ∅

theorem live_cross {t : Finset ι} {i j : ι} (hj : Live t j) :
    Live (flip (flip t i) j) i := by
  unfold Live
  rw [flip_comm (flip t i) j i, flip_twice]
  exact hj

theorem live_back {t : Finset ι} {i j : ι} (hi : Live t i) :
    Live (flip (flip t i) j) j := by
  unfold Live
  rw [flip_twice]
  exact hi

/-- The deletion and switch rows involving only fresh triples. -/
def FreshClosed (b : Finset ι → ι → ι → A) : Prop :=
  (∀ t, odd t → ∀ i j k, Live t i → Live t j → Live t k →
    b t i j + b t j k = b t i k) ∧
  (∀ t, odd t → ∀ i j, Live t i → Live t j →
    b (flip (flip t i) j) i j = -b t i j)

/-- No prior choice of local potential is needed. -/
theorem fill_fresh [Fintype ι] (o : ι) (b : Finset ι → ι → ι → A)
    (hb : FreshClosed b) :
    ∃ w : Finset ι → A, w ∅ = 0 ∧ ∀ t, odd t → ∀ i j, Live t i → Live t j →
      b t i j = boundary w t i j := by
  classical
  let root (t : Finset ι) := if h : ∃ i, Live t i then h.choose else o
  let h (t : Finset ι) (i : ι) := b t i (root t)
  have he : ∀ t, odd t → ∀ i j, Live t i → Live t j → localDiff h t i j = b t i j := by
    intro t ht i j hi hj
    have hex : ∃ k, Live t k := ⟨i, hi⟩
    have hr : Live t (root t) := by
      simp only [root, dite_eq_left hex]
      exact hex.choose_spec
    exact sub_eq_of_eq_add (hb.1 t ht i j (root t) hi hj hr).symm
  have hp : Punctured h := by
    intro t ht i j hi hj
    have hu : odd (flip (flip t i) j) := by simp [ht]
    rw [he _ hu i j (live_cross hj) (live_back hi), he t ht i j hi hj]
    exact hb.2 t ht i j hi hj
  obtain ⟨w, hw, hf⟩ := fill_punctured o h hp
  refine ⟨w, hw, ?_⟩
  intro t ht i j hi hj
  exact (he _ ht i j hi hj).symm.trans (hf t ht i j hi hj)

/-- A finite family of blocks attached in order. At a given step, every
coordinate outside the earlier support is either zero or visible on
a fresh face. No condition is imposed on the overlap coordinates. -/
structure Attachment (V : Type*) [AddCommGroup V] (ι A : Type*) [DecidableEq ι]
    [AddCommGroup A] (old large K : V → Prop) where
  read : V → Finset ι → ι → ι → A
  put : (Finset ι → A) → V
  closed : ∀ z, K z → large z → FreshClosed (read z)
  output : ∀ w, w ∅ = 0 → K (put w) ∧ large (put w)
  read_put : ∀ w, w ∅ = 0 → ∀ t, odd t → ∀ i j, Live t i → Live t j →
    read (put w) t i j = boundary w t i j
  outside : ∀ z y, K z → large z → K y → large y →
    (∀ t, odd t → ∀ i j, Live t i → Live t j → read z t i j = read y t i j) →
    old (z - y)

theorem reduce_one {V : Type*} [AddCommGroup V] [Fintype ι] (o : ι)
    {old large K : V → Prop} (d : Attachment V ι A old large K)
    (sub_closed : ∀ x y, K x → K y → K (x - y)) (z : V) (hz : K z) (hs : large z) :
    ∃ w : Finset ι → A, w ∅ = 0 ∧ K (z - d.put w) ∧ old (z - d.put w) := by
  obtain ⟨w, h0, hw⟩ := fill_fresh o _ (d.closed z hz hs)
  obtain ⟨hk, hl⟩ := d.output w h0
  refine ⟨w, h0, sub_closed _ _ hz hk, d.outside z _ hz hs hk hl ?_⟩
  intro t ht i j hi hj
  exact (hw t ht i j hi hj).trans (d.read_put w h0 t ht i j hi hj).symm

/-- A filling with a separate vector of coefficients for every glued block. -/
theorem reduce_chain {V : Type*} [AddCommGroup V] [Fintype ι] (o : ι)
    (support : ℕ → V → Prop) (K : V → Prop)
    (d : ∀ n : ℕ, Attachment V ι A (support n) (support (n+1)) K)
    (sub_closed : ∀ x y, K x → K y → K (x - y))
    (stage : ℕ) (z : V) (hz : K z) (hs : support stage z) :
    ∃ (y : V) (w : ℕ → Finset ι → A), K y ∧ support 0 y ∧
      (∀ j, w j ∅ = 0) ∧ z = y + ∑ j ∈ Finset.range stage, (d j).put (w j) := by
  induction stage generalizing z with
  | zero => exact ⟨z, fun _ _ => 0, hz, hs, fun _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨u, h0, hk, hs'⟩ := reduce_one o (d n) sub_closed z hz hs
    obtain ⟨y, v, hy, hv, hzero, eq⟩ := ih _ hk hs'
    let w (j : ℕ) := if j = n then u else v j
    refine ⟨y, w, hy, hv, ?_, ?_⟩
    · intro j
      by_cases hj : j = n <;> simp [w, hj, hzero, h0]
    · have hsum : (∑ j ∈ Finset.range n, (d j).put (w j)) =
          ∑ j ∈ Finset.range n, (d j).put (v j) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hne := ne_of_lt (Finset.mem_range.mp hj)
        simp [w, hne]
      rw [Finset.sum_range_succ, hsum, ← add_assoc, ← eq, show w n = u by simp [w]]
      abel

end BeilinsonSoule.Cube

#print axioms BeilinsonSoule.Cube.fill
#print axioms BeilinsonSoule.Cube.fill_punctured


#print axioms BeilinsonSoule.Cube.reduce_chain
