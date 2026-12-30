module

public import BeilinsonSoule.Cube
public import Mathlib.Data.Fintype.Card

/-!
Extending the geometric data of one pentad by a point. The pair sums in
two choices of one slot add to D. Given five initial lists of fibres,
uniqueness through two distinct rows and complementary completion of
three residual pairs suffice for all sixteen lists. No division in the
elliptic group is used.
-/

@[expose] public section

namespace BeilinsonSoule.Completion

open Cube

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G]

def value (p : ι → G) (D : G) (s : Finset ι) (i : ι) : G :=
  if i ∈ s then D - p i else p i

def step (p : ι → G) (D : G) (s : Finset ι) (i : ι) : G :=
  (if odd s then D else 0) - value p D s i

@[simp] theorem value_flip (p : ι → G) (D : G) (s : Finset ι) (i : ι) :
    value p D (flip s i) i = D - value p D s i := by
  by_cases h : i ∈ s <;> simp [value, h]

theorem value_other (p : ι → G) (D : G) (s : Finset ι) {i j : ι} (h : i ≠ j) :
    value p D (flip s i) j = value p D s j := by
  simp [value, mem_flip_ne (Ne.symm h)]

theorem reverse_step (p : ι → G) (D : G) (s : Finset ι) (i : ι) :
    step p D (flip s i) i = -step p D s i := by
  by_cases h : odd s <;> simp [step, h]

theorem square_step (p : ι → G) (D : G) (s : Finset ι) (i j : ι) :
    step p D s i + step p D (flip s i) j =
    step p D s j + step p D (flip s j) i := by
  by_cases e : i = j
  · rw [e]
  simp only [step, odd_flip, value_other p D s e, value_other p D s (Ne.symm e)]
  abel

def Totals (p : ι → G) (M D : G) (a : Finset ι → G) : Prop :=
  a ∅ = M ∧ ∀ s i, a (flip s i) = a s + step p D s i

variable [Fintype ι]

theorem exists_totals (p : ι → G) (M D : G) : ∃ a : Finset ι → G, Totals p M D a := by
  obtain ⟨g, h0, dg⟩ := integrateOn (step p D) (reverse_step p D) (square_step p D)
    (Finset.univ : Finset ι)
  refine ⟨fun s => M + g s, by simp [h0], ?_⟩
  intro s i
  dsimp only
  rw [dg s i (Finset.mem_univ _), add_assoc]

theorem sum_flip (p : ι → G) (D : G) (s : Finset ι) (i : ι) :
    (∑ j, value p D (flip s i) j) =
    (∑ j, value p D s j) + D - value p D s i - value p D s i := by
  have he : (∑ j ∈ Finset.univ.erase i, value p D (flip s i) j) =
      ∑ j ∈ Finset.univ.erase i, value p D s j := by
    refine Finset.sum_congr rfl ?_
    intro j h
    exact value_other p D s (Ne.symm (Finset.mem_erase.mp h).1)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (value p D s) (Finset.mem_univ i), he, value_flip]
  abel

variable {p : ι → G} {M D : G} {a : Finset ι → G}

theorem total_sum (h : Totals p M D a) (hp : (∑ i, p i) = M + M) (s : Finset ι) :
    (∑ i, value p D s i) = a s + a s + if odd s then D else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [odd, value, h.1, hp]
  | @insert i s hi ih =>
    have e : insert i s = flip s i := by simp [Cube.flip, hi]
    rw [e, sum_flip, h.2, ih]
    by_cases hos : odd s <;> simp [step, hos] <;> abel

omit [Fintype ι] in
theorem adjacent (h : Totals p M D a) {s : Finset ι} (even : ¬ odd s) (i : ι) :
    a (flip s i) = a s - value p D s i := by
  rw [h.2]
  simp [step, even, sub_eq_add_neg]

theorem complementary (h : Totals p M D a) (hp : (∑ i, p i) = M + M)
    {t : Finset ι} (ht : odd t) {i j : ι} (ne : i ≠ j) :
    a (flip (flip t i) j) =
      ((∑ k, value p D t k) - value p D t i - value p D t j) - a t := by
  rw [h.2, h.2, total_sum h hp, ite_eq_left ht]
  simp only [step, odd_flip, ite_eq_left ht, ite_eq_right (not_not.mpr ht), value_other p D t ne]
  abel


/-! It suffices to glue any three of the available triples that have
two rows in common. The ambient size may exceed five. -/

variable {C : Type*}

def AllRows (R : ι → C → Prop) : Prop := ∃ c, ∀ i, R i c

def Except (R : ι → C → Prop) (i j : ι) : Prop := ∃ c, ∀ k, k ≠ i → k ≠ j → R k c

def Rigid (R : ι → C → Prop) : Prop :=
  ∀ c d i j, i ≠ j → R i c → R j c → R i d → R j d → c = d

omit [Fintype ι] in
theorem glue {R : ι → C → Prop} (rigid : Rigid R) {i j k u v : ι}
    (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k)
    (hu : u ≠ i ∧ u ≠ j ∧ u ≠ k) (hv : v ≠ i ∧ v ≠ j ∧ v ≠ k) (huv : u ≠ v)
    (a : Except R i j) (b : Except R i k) (c : Except R j k) : AllRows R := by
  obtain ⟨x, hx⟩ := a
  obtain ⟨y, hy⟩ := b
  obtain ⟨z, hz⟩ := c
  have exy := rigid x y u v huv (hx u hu.1 hu.2.1) (hx v hv.1 hv.2.1)
    (hy u hu.1 hu.2.2) (hy v hv.1 hv.2.2)
  have exz := rigid x z u v huv (hx u hu.1 hu.2.1) (hx v hv.1 hv.2.1)
    (hz u hu.2.1 hu.2.2) (hz v hv.2.1 hv.2.2)
  subst y
  subst z
  refine ⟨x, ?_⟩
  intro l
  by_cases e : l = i
  · subst l; exact hz i hi hj
  by_cases f : l = j
  · subst l; exact hy j (Ne.symm hi) hk
  exact hx l e f

theorem spare (size : 5 ≤ Fintype.card ι) (i j k : ι) :
    ∃ u v, (u ≠ i ∧ u ≠ j ∧ u ≠ k) ∧ (v ≠ i ∧ v ≠ j ∧ v ≠ k) ∧ u ≠ v := by
  have h : 1 < (((Finset.univ.erase i).erase j).erase k).card := by
    have a := Finset.pred_card_le_card_erase (s := Finset.univ) (a := i)
    have b := Finset.pred_card_le_card_erase (s := Finset.univ.erase i) (a := j)
    have c := Finset.pred_card_le_card_erase (s := (Finset.univ.erase i).erase j) (a := k)
    rw [Finset.card_univ] at a
    omega
  obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp h
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu hv
  exact ⟨u, v, ⟨hu.2.2, hu.2.1, hu.1⟩, ⟨hv.2.2, hv.2.1, hv.1⟩, huv⟩

theorem propagate (size : 5 ≤ Fintype.card ι) (R : Finset ι → ι → C → Prop)
    (rigid : ∀ t, odd t → Rigid (R t))
    (base : ∀ t, t.card = 1 → AllRows (R t))
    (other : ∀ t, odd t → ∀ i j, i ≠ j → AllRows (R t) → Except (R (flip (flip t i) j)) i j)
    (t : Finset ι) (ht : odd t) : AllRows (R t) := by
  suffices H : ∀ n, ∀ s : Finset ι, s.card ≤ n → odd s → AllRows (R s) from H _ t le_rfl ht
  intro n
  induction n with
  | zero =>
    intro s h ho
    unfold odd at ho
    omega
  | succ n ih =>
    intro s h ho
    by_cases small : s.card = 1
    · exact base s small
    have big : 2 < s.card := by unfold odd at ho; omega
    obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp big
    obtain ⟨u, v, hu, hv, huv⟩ := spare size i j k
    have getRows : ∀ x y, x ∈ s → y ∈ s → x ≠ y → Except (R s) x y := by
      intro x y hx hy ne
      have hy' : y ∈ s.erase x := Finset.mem_erase.mpr ⟨Ne.symm ne, hy⟩
      have hxy : (flip (flip s x) y).card ≤ n := by
        simp only [Cube.flip, ite_eq_left hx, ite_eq_left hy', Finset.card_erase_of_mem hy',
          Finset.card_erase_of_mem hx]
        omega
      have hodd : odd (flip (flip s x) y) := by simp [ho]
      have r := other _ hodd x y ne (ih _ hxy hodd)
      rw [flip_comm (flip s x) y x, flip_twice, flip_twice] at r
      exact r
    exact glue (rigid s ho) hij hik hjk hu hv huv (getRows i j hi hj hij)
      (getRows i k hi hk hik) (getRows j k hj hk hjk)

variable {P : Type*}

def choose (X Y : ι → P) (s : Finset ι) (i : ι) := if i ∈ s then Y i else X i

/-- Two-completion rule applied to the three retained residual pairs.
The new common sum is computed from the old common sum and pair sums. -/
def SwitchRule (inc : G → P → C → Prop) (z : Finset ι → ι → P)
    (v : Finset ι → ι → G) (a : Finset ι → G) : Prop :=
  ∀ t, odd t → ∀ i j, i ≠ j → AllRows (fun k => inc (a t) (z t k)) →
    Except (fun k => inc (((∑ l, v t l) - v t i - v t j) - a t) (z t k)) i j

theorem complete (size : 5 ≤ Fintype.card ι)
    (h : Totals p M D a) (hp : (∑ i, p i) = M + M)
    (X Y : ι → P) (inc : G → P → C → Prop)
    (rigid : ∀ t, odd t → Rigid (fun i => inc (a t) (choose X Y t i)))
    (base : ∀ t, t.card = 1 → AllRows (fun i => inc (a t) (choose X Y t i)))
    (sw : SwitchRule inc (choose X Y) (value p D) a)
    (t : Finset ι) (ht : odd t) : AllRows (fun i => inc (a t) (choose X Y t i)) := by
  refine propagate size (fun s i => inc (a s) (choose X Y s i)) rigid base ?_ t ht
  intro s hs i j ne all
  obtain ⟨c, hc⟩ := sw s hs i j ne all
  refine ⟨c, ?_⟩
  intro k hk hk'
  rw [complementary h hp hs ne]
  simpa only [choose, mem_flip_ne hk', mem_flip_ne hk] using hc k hk hk'

end BeilinsonSoule.Completion

#print axioms BeilinsonSoule.Completion.complete
#print axioms BeilinsonSoule.Completion.exists_totals
