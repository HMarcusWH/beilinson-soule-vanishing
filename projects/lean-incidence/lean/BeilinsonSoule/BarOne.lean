module

public import BeilinsonSoule.BarBridge

/-!
The comparison theorem for balanced inputs in ONE-SIMPLEX. All chains,
including the finite corrections and the comparison boundary, are explicit.
The alphabet is any list of distinct labels. A match for each label can be
a different permutation with different group elements on its sheets.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Bar

open Sides Classical

variable {X I G : Type*} [Group G]

/-- Every ratio is in one finite subgroup. -/
def FiniteWord (w : List G) : Prop :=
  ∃ S : G → Prop, {p | S p}.Finite ∧ S 1 ∧
    (∀ a b, S a → S b → S (a*b)) ∧ (∀ a, S a → S (a⁻¹)) ∧
    ∀ a ∈ w, ∀ b ∈ w, S (a*b⁻¹)

namespace Matching

variable [Fintype I] (A : Matching X I G)

theorem finite_word {u : List X} (out : ∃ j, j ∉ u)
    {t : List (Wreath I G)} (h : ∀ a ∈ t, A.Fits u a) : FiniteWord t := by
  refine ⟨A.Fixes u, A.finite_fix out, ?_, fun _ _ => A.fixes_mul,
    fun _ => A.fixes_inv, fun _ ha _ hb => A.fixes (h _ ha) (h _ hb)⟩
  intro j _ i
  exact one_mul _

theorem finite_face {w : List X} (nd : w.Nodup) {u : List X} (lt : u.length < w.length) :
    FiniteWord (u.map A.edge) := by
  refine A.finite_word (outside_of_short nd lt) ?_
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact A.fits_edge hx

theorem finite_correction {w : List X} (nd : w.Nodup) :
    Over FiniteWord (b (w.map A.edge) - A.corrected w) := by
  rw [corrected, sub_sub_cancel]
  refine (over_faces w).bind (extend A.h) ?_
  intro t ht
  rw [eval]
  refine Over.weaken (A.h_in t) ?_
  exact fun _ h => A.finite_word (outside_of_short nd (u := t) (by omega)) h

def comparison (w : List X) : Chain G :=
  head 1 (both w A.raw) - both w A.bridge + Wreath.transfer (A.h w)

theorem comparison_len (w : List X) : Len (w.length+1) (A.comparison w) := by
  have e := both_len w A.raw 0 A.raw_len
  rw [Nat.add_zero] at e
  exact ((head_len 1 e).sub (both_len w A.bridge 1 A.bridge_len)).add
    (Wreath.transfer_len (A.h_len w))

theorem compare {w : List X} (nd : w.Nodup) (big : 2 ≤ w.length) :
    coin (d (A.comparison w)) =
      coin (Wreath.transfer (A.corrected w) - sign w.length • A.inp w) := by
  have e : both w (fun u v => coin
      (A.raw u v - d (A.bridge u v) - diff A.bridge u v)) =
      both w (fun u v => (if v = [] then coin (A.remain u) else 0) -
        (if u = [] then coin (A.inp v) else 0)) :=
    both_congr nd (fun _ _ h => A.split_identity nd big h)
  rw [both_sub w (fun u v => if v = [] then coin (A.remain u) else 0),
    Sides.left w (fun u => coin (A.remain u)), Sides.right w (fun v => coin (A.inp v))] at e
  rw [← both_map, both_sub, both_sub, ← both_map w A.bridge, closed, sub_zero, remain,
    map_sub, map_sub] at e
  rw [comparison, map_add, map_sub, d_head, d_both_raw, map_zero, sub_zero, map_add, map_sub,
    e, map_sub, map_smul]
  abel

/-- A relative cycle supported on one simplex, and a chain of the indicated
length witnessing agreement after transfer. -/
theorem one_simplex {w : List X} (nd : w.Nodup) (big : 2 ≤ w.length) :
    ∃ (y : List (Wreath I G)) (c : Chain (Wreath I G)) (k : Chain G),
      y.length = w.length ∧
      (∀ t : List X, t.Sublist w → t.length < w.length → FiniteWord (t.map A.edge)) ∧
      y = w.map A.edge ∧ Len w.length c ∧ coin (d c) = 0 ∧
      Over FiniteWord (b y - c) ∧ Cycle w.length (Wreath.transfer c) ∧
      Len (w.length+1) k ∧
      coin (d k) = coin (Wreath.transfer c - sign w.length • A.inp w) ∧
      Bounds w.length (Wreath.transfer c - sign w.length • A.inp w) := by
  refine ⟨w.map A.edge,A.corrected w,A.comparison w,List.length_map _,
    fun _ _ lt => A.finite_face nd lt,rfl,A.corrected_len _,A.corrected_cycle nd big,
    A.finite_correction nd,A.transferred_cycle nd big,A.comparison_len _,A.compare nd big,
    A.comparison w,A.comparison_len _,?_⟩
  rw [← norm_coin, A.compare nd big, norm_coin]

end Matching
end BeilinsonSoule.Bar
