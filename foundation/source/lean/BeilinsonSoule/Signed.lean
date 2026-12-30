module

public import BeilinsonSoule.Cube
public import Mathlib.Data.Fintype.Card

/-!
Direct signed coefficients. The rows have their increasing orders. No
skew extension, triangular equations, or potentials are assumed. At the end
the weight at the empty mask and all unused odd weights are zero, so the
remaining fifteen weights are determined by the given 160 coordinates.
-/

@[expose] public section

namespace BeilinsonSoule.Signed

open Cube

abbrev I := Fin 5
abbrev Mask := Finset I
abbrev Array3 (A : Type*) := Mask → I → I → A

variable {A : Type*} [AddCommGroup A]

def sgn (i : I) (x : A) := if i.val % 2 = 0 then x else -x

@[simp] theorem twice (i : I) (x : A) : sgn i (sgn i x) = x := by
  by_cases h : i.val % 2 = 0 <;> simp [sgn, h]

@[simp] theorem sgn_zero (i : I) : sgn i (0 : A) = 0 := by simp [sgn]

@[simp] theorem sgn_neg (i : I) (x : A) : sgn i (-x) = -sgn i x := by
  by_cases h : i.val % 2 = 0 <;> simp [sgn, h]

def orient (i j : I) (x : A) := -sgn i (sgn j x)

@[simp] theorem orient_twice (i j : I) (x : A) :
    orient i j (orient i j x) = x := by
  by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
    simp [orient, sgn, hi, hj]

@[simp] theorem orient_neg (i j : I) (x : A) :
    orient i j (-x) = -orient i j x := by simp [orient]

/-- At missing indices i < j < k the three positions in the corresponding
triples are i, j-1 and k-2. Only i<j entries of b are used. -/
def Cycle (b : Array3 A) : Prop :=
  (∀ t, odd t → ∀ i j k, i < j → j < k →
    sgn i (b t j k) - sgn j (b t i k) + sgn k (b t i j) = 0) ∧
  (∀ t, odd t → ∀ i j, i < j → b t i j + b (flip (flip t i) j) i j = 0)

/-- At i < j the two deletion orders give opposite signs. -/
def Represents (b : Array3 A) (w : Mask → A) : Prop :=
  (w ∅ = 0) ∧ (∀ t, odd t → w t = 0) ∧
    ∀ t, odd t → ∀ i j, i < j → b t i j = orient i j (w (flip t i) - w (flip t j))

theorem deletion (i j k : I) (x y z : A) :
    sgn i y - sgn j z + sgn k x = 0 ↔
      orient i j x + orient j k y = orient i k z := by
  have inv (v : A) : sgn i (sgn j (sgn k v)) = 0 ↔ v = 0 := by
    constructor
    · intro h
      simpa only [twice, sgn_zero] using congrArg (fun u => sgn k (sgn j (sgn i u))) h
    · intro h; simp [h]
  rw [← inv]
  have e : sgn i (sgn j (sgn k (sgn i y - sgn j z + sgn k x))) =
      orient i k z - (orient i j x + orient j k y) := by
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
      by_cases hk : k.val % 2 = 0 <;> simp only [orient, sgn, hi, hj, hk, ite_true, ite_false] <;> abel
  rw [e, sub_eq_zero, eq_comm]

def reindex (b : Array3 A) (t : Mask) (i j : I) :=
  if i < j then orient i j (b t i j)
  else if j < i then -orient j i (b t j i)
  else 0

@[simp] theorem diag (b : Array3 A) (t : Mask) (i : I) : reindex b t i i = 0 := by
  simp [reindex]

theorem reverse (b : Array3 A) (t : Mask) (i j : I) :
    reindex b t i j = -reindex b t j i := by
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [reindex, hij, not_lt_of_ge hij.le]
  · subst j; simp
  · simp [reindex, hij, not_lt_of_ge hij.le]

theorem converted {b : Array3 A} (h : Cycle b) : Closed (reindex b) := by
  constructor
  · intro t ht i j k
    have hu : ∀ i j, i < j →
        reindex b t i j = reindex b t 0 j - reindex b t 0 i := by
      intro i j ij
      by_cases hi : i = 0
      · subst i; simp
      have oi : (0 : I) < i := lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)
      have hj := lt_trans oi ij
      have hh := (deletion ..).mp (h.1 t ht 0 i j oi ij)
      simp only [reindex, ite_eq_left ij, ite_eq_left oi, ite_eq_left hj]
      rw [← hh]; abel
    have e : ∀ i j, reindex b t i j = reindex b t 0 j - reindex b t 0 i := by
      intro a b'
      rcases lt_trichotomy a b' with p | p | p
      · exact hu _ _ p
      · subst a; simp
      · rw [reverse, hu _ _ p, neg_sub]
    rw [e i j, e j k, e i k]; abel
  · intro t ht i j
    have hu : ∀ i j, i < j →
        reindex b (flip (flip t i) j) i j = -reindex b t i j := by
      intro a c p
      have h' := (eq_neg_of_add_eq_zero_left (h.2 t ht a c p))
      simp only [reindex, ite_eq_left p]
      rw [h', orient_neg, neg_neg]
    rcases lt_trichotomy i j with p | p | p
    · exact hu _ _ p
    · subst j; simp
    · rw [reverse b _ i j, reverse b t i j, flip_comm, hu _ _ p]

theorem exists_weights {b : Array3 A} (h : Cycle b) :
    ∃ w, Represents b w := by
  obtain ⟨w, hw, he⟩ := Cube.fill 0 _ (converted h)
  refine ⟨fun s => if odd s then 0 else w s, by simp [odd, hw], ?_, ?_⟩
  · intro t ht; simp [ht]
  intro t ht i j ij
  have hi : ¬ odd (flip t i) := by simp [ht]
  have hj : ¬ odd (flip t j) := by simp [ht]
  simp only [ite_eq_right hi, ite_eq_right hj]
  have e := he t ht i j
  simp only [reindex, ite_eq_left ij, boundary] at e
  rw [← e, orient_twice]

theorem is_cycle {b : Array3 A} {w : Mask → A} (h : Represents b w) : Cycle b := by
  constructor
  · intro t ht i j k ij jk
    apply (deletion ..).mpr
    rw [h.2.2 _ ht i j ij, h.2.2 _ ht j k jk, h.2.2 _ ht i k (lt_trans ij jk)]
    simp only [orient_twice]
    abel
  · intro t ht i j ij
    have h' : odd (flip (flip t i) j) := by simp [ht]
    rw [h.2.2 _ ht i j ij, h.2.2 _ h' i j ij, flip_comm (flip t i) j i,
      flip_twice, flip_twice, ← neg_sub (w (flip t i)) (w (flip t j)), orient_neg, add_neg_cancel]

theorem agrees {b : Array3 A} {w v : Mask → A} (hw : Represents b w) (hv : Represents b v)
    (t : Mask) (ht : odd t) (i j : I) :
    w (flip t i) - w (flip t j) = v (flip t i) - v (flip t j) := by
  have hu : ∀ a c, a < c → w (flip t a) - w (flip t c) = v (flip t a) - v (flip t c) := by
    intro a c p
    have he := (hw.2.2 t ht a c p).symm.trans (hv.2.2 t ht a c p)
    simpa only [orient_twice] using congrArg (orient a c) he
  rcases lt_trichotomy i j with p | p | p
  · exact hu _ _ p
  · subst j; simp
  · rw [← neg_sub (w (flip t j)), hu j i p, neg_sub]

theorem unique {b : Array3 A} {w v : Mask → A} (hw : Represents b w) (hv : Represents b v) :
    w = v := by
  funext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : odd s
    · rw [hw.2.1 s hs, hv.2.1 s hs]
    by_cases hz : s = ∅
    · subst s; exact hw.1.trans hv.1.symm
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hz
    let t := s.erase i
    have ht : odd t := by
      rw [show t = flip s i by simp [Cube.flip, t, hi]]
      exact (odd_flip ..).mpr hs
    have hp : t.Nonempty := Finset.card_pos.mp (by unfold odd at ht; omega)
    obtain ⟨j, hj⟩ := hp
    have hlt : t.erase j ⊂ s :=
      lt_trans (Finset.erase_ssubset hj) (Finset.erase_ssubset hi)
    have eq := agrees hw hv t ht i j
    have he : flip t i = s := by simp [t, Cube.flip, Finset.insert_erase hi]
    rw [he, show flip t j = t.erase j by simp [Cube.flip, hj], ih _ hlt] at eq
    exact sub_left_inj.mp eq

theorem signed_exact (b : Array3 A) :
    Cycle b ↔ ∃! w : Mask → A, Represents b w := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := exists_weights h
    exact ⟨w, hw, fun _ hg => unique hg hw⟩
  · rintro ⟨w, hw, _⟩
    exact is_cycle hw

end BeilinsonSoule.Signed

#print axioms BeilinsonSoule.Signed.signed_exact
