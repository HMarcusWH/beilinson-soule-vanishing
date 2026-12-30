module

public import BeilinsonSoule.Completion

/-!
The four independently computed residual pairs are one and the same.
Geometric hypotheses: each complementary triple has a pencil, the
extra row exists there, two rows determine a pencil, the residual at
a point is unique, and complementary completion holds for each of the
three-pair inputs in the argument. All equalities are in the original
additive group, before any division or tensoring.
-/

@[expose] public section

namespace BeilinsonSoule.Pentad

variable {G P C : Type*} [AddCommGroup G]
abbrev I := Fin 4

theorem others {i j : I} (ne : i ≠ j) :
    ∃ k l : I, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by
  have two : 1 < ((Finset.univ.erase i).erase j).card := by
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm ne, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp [I]
  obtain ⟨k, l, hk, hl, hkl⟩ := Finset.one_lt_card_iff.mp two
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk hl
  exact ⟨k, l, hk.2, hk.1, hl.2, hl.1, hkl⟩

theorem total_four {p : I → G} {M m : G} (hp : (∑ i, p i) = M + m)
    {i j k l : I} (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i)
    (lj : l ≠ j) (kl : k ≠ l) :
    p k + p l + (M - m) - (M - p i) = M - p j := by
  have h : ({k,l,i,j} : Finset I) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [I, ij, ki, kj, li, lj, kl]
  rw [← h] at hp
  simp only [Finset.sum_insert (by simp [ki, kj, kl] : k ∉ ({l,i,j} : Finset I)),
    Finset.sum_insert (by simp [li, lj] : l ∉ ({i,j} : Finset I)),
    Finset.sum_insert (by simp [ij] : i ∉ ({j} : Finset I)), Finset.sum_singleton] at hp
  calc
    _ = (p k + (p l + (p i + p j))) - m - p j := by abel
    _ = _ := by rw [hp]; abel

structure Data (G P C : Type*) [AddCommGroup G] where
  sum : P → G
  inc : G → P → C → Prop
  X : I → P
  Y : I → P
  pencil : I → C
  M : G
  m : G
  total : (∑ i, sum (X i)) = M + m
  fresh : ∀ i, sum (Y i) = M - m
  core : ∀ i j, j ≠ i → inc (M - sum (X i)) (X j) (pencil i)
  extra : ∀ i, inc (M - sum (X i)) (Y i) (pencil i)
  determined : ∀ i c k l, k ≠ i → l ≠ i → k ≠ l →
    inc (M - sum (X i)) (X k) c → inc (M - sum (X i)) (X l) c → c = pencil i
  residual : ∀ i z, sum z = M - m → inc (M - sum (X i)) z (pencil i) → z = Y i
  switch : ∀ i k l, k ≠ i → l ≠ i → k ≠ l →
    let a := M - sum (X i)
    inc a (X k) (pencil i) → inc a (X l) (pencil i) → inc a (Y i) (pencil i) →
    let b := sum (X k) + sum (X l) + sum (Y i) - a
    ∃ c, inc b (X k) c ∧ inc b (X l) c ∧ inc b (Y i) c

theorem agree (d : Data G P C) (i j : I) : d.Y i = d.Y j := by
  by_cases ne : i = j
  · rw [ne]
  obtain ⟨k, l, ki, kj, li, lj, kl⟩ := others ne
  have h := d.switch i k l ki li kl (d.core i k ki) (d.core i l li) (d.extra i)
  dsimp only at h
  have he := total_four (p := fun u => d.sum (d.X u)) d.total ne ki kj li lj kl
  rw [d.fresh i, he] at h
  obtain ⟨c, ck, cl, cy⟩ := h
  rw [d.determined j c k l kj lj kl ck cl] at cy
  exact d.residual j (d.Y i) (d.fresh i) cy

theorem unique (d : Data G P C) :
    ∃! y, d.sum y = d.M - d.m ∧ ∀ i, d.inc (d.M - d.sum (d.X i)) y (d.pencil i) := by
  refine ⟨d.Y 0, ⟨d.fresh 0, ?_⟩, ?_⟩
  · intro i
    rw [agree d 0 i]
    exact d.extra i
  · intro y h
    exact d.residual 0 y h.1 (h.2 0)

end BeilinsonSoule.Pentad

#print axioms BeilinsonSoule.Pentad.unique
