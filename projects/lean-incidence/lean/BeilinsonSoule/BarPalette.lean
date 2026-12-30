module

public import BeilinsonSoule.BarFrames

/-!
Assemble the coloring. Separate small faces by size and allow one place
per size. Each large color uses the two places of an averaged line.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar.Frames

open Finset Overlap

variable {G : Type*} [Group G] [DecidableEq G] {V : Type*}
  {s : Finset V} {T : V → Finset G} {M L : ℕ}

variable (P : Frames s T M L)

def color (F : Finset G) := if M < F.card then M+P.f F else F.card-1

def vertex (F : Finset G) :=
  if M < F.card then (P.line (P.c F)).mean (P.U F) else av F (fun a => b [a])

def edge (F H : Finset G) :=
  if M < F.card then (P.line (P.c F)).arc (P.U F) (P.U H) else 0

def cap (M i : ℕ) := if i < M then 1 else 2

variable {P} {F H K : Finset G}

theorem big_iff (gf : Good s T F) (gh : Good s T H) (eq : P.color F = P.color H) :
    M < F.card ↔ M < H.card := by
  have a := card_pos.mpr gf.1
  have b' := card_pos.mpr gh.1
  unfold color at eq
  split at eq <;> split at eq <;> omega

theorem small_eq (gf : Good s T F) (gh : Good s T H) (comp : Compares F H)
    (eq : P.color F = P.color H) (sm : ¬ M < F.card) : F = H := by
  have sh := mt (big_iff gf gh eq).mpr sm
  have a := card_pos.mpr gf.1
  have b' := card_pos.mpr gh.1
  rw [color, color, ite_eq_right sm, ite_eq_right sh] at eq
  rcases comp with h | h
  · exact eq_of_subset_of_card_le h (by omega)
  · exact (eq_of_subset_of_card_le h (by omega)).symm

theorem large_pair (gf : Good s T F) (gh : Good s T H) (comp : Compares F H)
    (eq : P.color F = P.color H) (bf : M < F.card) :
    M < H.card ∧ P.c F = P.c H ∧ Lines.Along (P.S (P.c F)) (P.U F) (P.U H) := by
  have bh := (big_iff gf gh eq).mp bf
  rw [color, color, ite_eq_left bf, ite_eq_left bh] at eq
  exact ⟨bh, P.step F H gf gh bf bh comp (Nat.add_left_cancel eq)⟩

variable (P)

theorem vertex_length (F : Finset G) : Len 1 (P.vertex F) := by
  rw [vertex]
  split
  · exact Lines.mean_len _ _
  · exact av_len (fun _ _ => over_b rfl)

theorem vertex_d (gf : Good s T F) : d (P.vertex F) = b [] := by
  rw [vertex]
  split
  · next bf => exact Lines.mean_d _ (P.ne F gf bf)
  · rw [av_map]
    simp only [d_b, faces, map_zero, sub_zero]
    exact av_const gf.1 _

theorem edge_length (gf : Good s T F) (gh : Good s T H) (comp : Compares F H)
    (eq : P.color F = P.color H) : Len 2 (P.edge F H) := by
  rw [edge]
  split
  · next bf => exact Lines.arc_len _ (large_pair gf gh comp eq bf).2.2
  · exact over_zero

theorem edge_d (gf : Good s T F) (gh : Good s T H) (comp : Compares F H)
    (eq : P.color F = P.color H) : d (P.edge F H) = P.vertex H - P.vertex F := by
  by_cases bf : M < F.card
  · obtain ⟨bh,c,along⟩ := large_pair gf gh comp eq bf
    rw [edge, ite_eq_left bf, vertex, vertex, ite_eq_left bf, ite_eq_left bh, ← c]
    exact Lines.arc_d _ along (P.ne _ gf bf) (P.ne _ gh bh)
  · have e := small_eq gf gh comp eq bf
    subst H
    rw [edge, ite_eq_right bf, map_zero, sub_self]

theorem edge_add (gf : Good s T F) (gh : Good s T H) (gk : Good s T K)
    (fh : Compares F H) (hk : Compares H K) (fk : Compares F K)
    (e : P.color F = P.color H) (q : P.color H = P.color K) :
    P.edge F H + P.edge H K = P.edge F K := by
  by_cases bf : M < F.card
  · obtain ⟨bh,c,x⟩ := large_pair gf gh fh e bf
    obtain ⟨bk,_,y⟩ := large_pair gh gk hk q bh
    have z := (large_pair gf gk fk (e.trans q) bf).2.2
    rw [← c] at y
    simp only [edge, ite_eq_left bf, ite_eq_left bh]
    rw [← c]
    exact Lines.arc_add (P.line (P.c F)) x y z (P.ne _ gf bf) (P.ne _ gh bh) (P.ne _ gk bk)
  · have h := mt (big_iff gf gh e).mpr bf
    simp only [edge, ite_eq_right bf, ite_eq_right h, add_zero]

theorem short (F H : Finset G) (bound : cap M (P.color F) < 2) : P.edge F H = 0 := by
  by_cases bf : M < F.card
  · rw [cap, color, ite_eq_left bf, ite_eq_right (by omega)] at bound
    omega
  · rw [edge, ite_eq_right bf]

def colors : Colors (Finset G) G where
  good := Good s T
  rel := Compares
  color := P.color
  cap := cap M
  pos i := by unfold cap; split <;> decide
  vertex := P.vertex
  edge := P.edge
  length1 F _ := P.vertex_length F
  length2 _ _ := P.edge_length
  aug _ := P.vertex_d
  diff _ _ := P.edge_d
  add _ _ _ := P.edge_add
  short F H _ _ _ _ := P.short F H

theorem color_trans (a : G) (gf : Good s T F) : P.color (move a F) = P.color F := by
  by_cases bf : M < F.card
  · simp [color, size, bf, (P.stable a F gf bf).1]
  · simp [color, size, bf]

theorem vertex_trans (a : G) (gf : Good s T F) : P.vertex (move a F) = trans a (P.vertex F) := by
  rw [vertex, vertex, size]
  by_cases bf : M < F.card
  · obtain ⟨_,c,u⟩ := P.stable a F gf bf
    rw [ite_eq_left bf, ite_eq_left bf, c, u, Lines.mean_trans]
  · simp only [ite_eq_right bf]
    have inj : Function.Injective (a * ·) := fun _ _ h => mul_left_cancel h
    rw [move, av_image inj, av_map]
    exact av_congr (fun x _ => (trans_b a [x]).symm)

theorem edge_trans (a : G) (gf : Good s T F) (gh : Good s T H) (comp : Compares F H)
    (eq : P.color F = P.color H) :
    P.edge (move a F) (move a H) = trans a (P.edge F H) := by
  rw [edge, edge, size]
  by_cases bf : M < F.card
  · obtain ⟨bh, _, along⟩ := large_pair gf gh comp eq bf
    obtain ⟨_, c, u⟩ := P.stable a F gf bf
    have v := (P.stable a H gh bh).2.2
    rw [ite_eq_left bf, ite_eq_left bf, c, u, v, Lines.arc_trans _ along]
  · simp [bf]

theorem natural (a : G) : P.colors.Natural (Finset.image (a * ·)) (a * ·) :=
  ⟨fun _ gf => P.color_trans a gf, fun _ gf => P.vertex_trans a gf,
    fun _ _ gf gh comp eq => P.edge_trans a gf gh comp eq⟩

theorem capacity (P : Frames s T M L) :
    P.colors.slots (List.range (M+L)) = M + 2*L := by
  have sm : ∀ i ≤ M, ((List.range i).map (cap M)).sum = i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
      simp [cap, show i < M from hi]
  have all : ∀ j, ((List.range (M+j)).map (cap M)).sum = M + 2*j := by
    intro j
    induction j with
    | zero => simpa using sm M le_rfl
    | succ j ih =>
      rw [← Nat.add_assoc, List.range_succ, List.map_append, List.sum_append, ih]
      simp [cap, Nat.mul_succ, Nat.add_assoc]
  exact all L

theorem allow {w : List G} {i : V} (hi : i ∈ s) (a : G) (h : w.toFinset ⊆ move a (T i)) :
    P.colors.Allowed (List.range (M+L)) w := by
  intro l r
  refine ⟨?_,r.2⟩
  intro F hF
  obtain ⟨ne,sub⟩ := r.1 _ hF
  have good : Good s T F := ⟨ne,i,hi,a,sub.trans h⟩
  refine ⟨good, List.mem_range.mpr ?_⟩
  change P.color F < M+L
  rw [color]
  split
  · next bf => exact Nat.add_lt_add_left (P.bound _ good bf) _
  · have := card_pos.mpr ne
    omega

end BeilinsonSoule.Bar.Frames
