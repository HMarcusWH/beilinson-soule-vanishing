module

public import BeilinsonSoule.BarMatching

/-! Averaging on the finite torsors of compatible permutations. -/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Bar

open Finset Classical

variable {X I G : Type*} [Group G]

def avHead (s : Finset X) : Chain X →ₗ[ℚ] Chain X := av s (fun x => head x)

theorem avHead_eq (s : Finset X) (z : Chain X) :
    avHead s z = av s (fun x => head x z) := by
  simp [avHead, av, LinearMap.sum_apply]

theorem d_avHead {s : Finset X} (ne : s.Nonempty) (z : Chain X) :
    d (avHead s z) = z - avHead s (d z) := by
  simp only [avHead_eq, av_map, d_head, av_sub, av_const ne]

theorem len_avHead {n : ℕ} (s : Finset X) {z : Chain X} (h : Len n z) :
    Len (n+1) (avHead s z) := by
  rw [avHead_eq]
  exact av_len fun i _ => head_len i h

theorem coin_avHead {s : Finset G} {g : G}
    (mem : ∀ x ∈ s, g*x ∈ s) (z : Chain G) :
    coin (avHead s (trans g z)) = coin (avHead s z) := by
  rw [avHead_eq, avHead_eq, av_map, av_map]
  rw [← av_permute (e := (g * ·)) mem
    (fun _ _ _ _ h => mul_left_cancel h) (fun x => coin (head x (trans g z)))]
  exact av_congr fun x _ => by
    rw [trans, ← push_head]
    exact coin_trans _ _

namespace Matching

variable [Fintype I] (A : Matching X I G)

theorem in_avHead {u : List X} {z : Chain (Wreath I G)} (h : A.In u z) :
    A.In u (avHead (A.pool u) z) := by
  rw [avHead_eq, av]
  apply Over.scale
  apply over_sum
  intro i hi
  have fit : A.Fits u i := by
    unfold pool at hi
    split at hi
    · simpa using hi
    · simp at hi
  refine Over.bind h (head i) ?_
  intro w hw
  rw [head_b]
  refine over_b ?_
  intro x hx
  rcases List.mem_cons.mp hx with rfl | e
  · exact fit
  · exact hw _ e

theorem fill_pool {u : List X} (outside : ∃ j, j ∉ u) (ne : u ≠ [])
    {z : Chain (Wreath I G)} (h : A.In u z) (hz : coin (d z) = 0) :
    coin (d (avHead (A.pool u) z)) = coin z := by
  have e := A.pool_nonempty outside ne
  obtain ⟨y,hy⟩ := e
  rw [d_avHead ⟨y,hy⟩, map_sub, sub_eq_self]
  refine coin_desc (U := A.Fits u) y ((A.mem_pool outside).mp hy)
    (coin.comp (avHead (A.pool u))) ?_ (A.in_d h) hz
  intro a g ha hg w
  refine coin_avHead ?_ _
  intro x hx
  exact (A.mem_pool outside).mpr (A.acts (A.fixes hg ha) ((A.mem_pool outside).mp hx))

end Matching
end BeilinsonSoule.Bar
