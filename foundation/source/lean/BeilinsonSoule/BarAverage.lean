module

public import BeilinsonSoule.BarOrbit

/-!
Finite uniform averages and comparison across different sets of frames.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar

open Finset

variable {I J K : Type*} {M M' : Type*} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup M'] [Module ℚ M']

def av (s : Finset I) (f : I → M) := (s.card : ℚ)⁻¹ • ∑ i ∈ s, f i

theorem av_const {s : Finset I} (ne : s.Nonempty) (x : M) : av s (fun _ => x) = x := by
  have pos : (s.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ne).ne'
  rw [av, sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ pos, one_smul]

theorem av_zero (s : Finset I) : av s (fun _ => (0 : M)) = 0 := by simp [av]

theorem av_map (L : M →ₗ[ℚ] M') (s : Finset I) (f : I → M) :
    L (av s f) = av s (fun i => L (f i)) := by rw [av, map_smul, map_sum, av]

theorem av_sub (s : Finset I) (f g : I → M) :
    av s (fun i => f i - g i) = av s f - av s g := by
  simp only [av, sum_sub_distrib, smul_sub]

theorem av_add (s : Finset I) (f g : I → M) :
    av s (fun i => f i + g i) = av s f + av s g := by
  simp only [av, sum_add_distrib, smul_add]

theorem av_congr {s : Finset I} {f g : I → M} (h : ∀ i ∈ s, f i = g i) :
    av s f = av s g := by rw [av, av, sum_congr rfl h]

theorem av_image [DecidableEq J] {s : Finset I} {e : I → J} (inj : Function.Injective e)
    (f : J → M) : av (s.image e) f = av s (fun i => f (e i)) := by
  rw [av, av, card_image_of_injective _ inj, sum_image inj.injOn]

theorem av_permute [DecidableEq I] {s : Finset I} {e : I → I}
    (mem : ∀ i ∈ s, e i ∈ s) (inj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (f : I → M) : av s (fun i => f (e i)) = av s f := by
  have ii : Set.InjOn e ↑s := fun i hi j hj eq => inj i hi j hj eq
  have sub : s.image e ⊆ s := by
    intro x h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact mem i hi
  have eq := eq_of_subset_of_card_le sub (card_image_of_injOn ii).ge
  rw [av, av, ← sum_image ii, eq]

theorem av_len {X : Type*} {s : Finset I} {f : I → Chain X} {n : ℕ}
    (h : ∀ i ∈ s, Len n (f i)) : Len n (av s f) :=
  (over_sum h).scale _

/-- Average the additivity identity over all three sets, keeping the
middle frame identical in each summand before taking the average. -/
theorem av_path {s : Finset I} {t : Finset J} {u : Finset K}
    (a : s.Nonempty) (b' : t.Nonempty) (c : u.Nonempty)
    {p : I → J → M} {q : J → K → M} {r : I → K → M}
    (h : ∀ i ∈ s, ∀ j ∈ t, ∀ k ∈ u, p i j + q j k = r i k) :
    av s (fun i => av t (p i)) + av t (fun j => av u (q j)) = av s (fun i => av u (r i)) := by
  have e : ∀ i ∈ s, av t (p i) + av t (fun j => av u (q j)) = av u (r i) := by
    intro i hi
    rw [← av_add]
    refine (av_congr (g := fun _ => av u (r i)) ?_).trans (av_const b' _)
    intro j hj
    rw [← av_const c (p i j), ← av_add]
    exact av_congr (h i hi j hj)
  rw [← av_const a (av t (fun j => av u (q j))), ← av_add]
  exact av_congr e

end BeilinsonSoule.Bar
