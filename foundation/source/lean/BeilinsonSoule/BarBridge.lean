module

public import BeilinsonSoule.BarMix
public import BeilinsonSoule.BarSides
public import BeilinsonSoule.BarCorrect

/-! The two parts of the differential in the comparison between
a matched family and the wreath-product simplex. -/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Bar.Matching

open Sides Classical

variable {X I G : Type*} [Group G] [Fintype I] (A : Matching X I G)

def raw (u v : List X) := A.mixL (b v) (b (u.map A.edge))

def bridge (u v : List X) :=
  if u = [] then head 1 (lists A.pos (b v)) else A.mixL (b v) (A.h u)

def inp (w : List X) := lists A.pos (b w) - lists A.neg (b w)

def remain (w : List X) := Wreath.transfer (A.corrected w) - d (Wreath.transfer (A.h w))

theorem raw_len (u v : List X) : Len (u.length + v.length + 0) (A.raw u v) :=
  A.mix_len (over_b (List.length_map _)) _

theorem bridge_len (u v : List X) : Len (u.length + v.length + 1) (A.bridge u v) := by
  rw [bridge]
  split
  · subst u
    simp only [List.length_nil, zero_add]
    exact head_len _ (lists_len _ (over_b rfl))
  · rw [Nat.add_right_comm]
    exact A.mix_len (A.h_len _) _

theorem d_raw (u v : List X) : d (A.raw u v) = diff A.raw u v := by
  rw [raw, A.mix_d (over_b (List.length_map A.edge)), diff, d_b, d_b]
  congr 1
  · rw [← push_faces]
    refine on_words ((A.mixL (b v)).comp (push A.edge))
      (extend (fun a => A.raw a v)) ?_ _
    intro a
    simp [raw]
  · rw [← mix_swap]
    congr 1
    refine on_words _ _ ?_ _
    intro a
    rw [eval, mix_swap, raw]

theorem d_both_raw (w : List X) : d (both w A.raw) = 0 := by
  rw [both_map, show (fun u v => d (A.raw u v)) = diff A.raw from
    funext fun u => funext (A.d_raw u), closed]

theorem zero_side (v : List X) :
    A.raw [] v - d (A.bridge [] v) - diff A.bridge [] v = - A.inp v := by
  have e : extend (A.bridge []) (faces v) = head 1 (lists A.pos (faces v)) := by
    refine on_words _ ((head 1).comp (lists A.pos)) ?_ _
    intro w
    simp [bridge]
  rw [diff, e, bridge, raw, List.map_nil, mix_start]
  simp only [ite_true, d_head, lists_d, d_b, faces, map_zero, List.length_nil,
    sign_zero, one_smul, zero_add, inp]
  abel

theorem single_side {x : X} {v : List X} (hx : x ∉ v) :
    coin (A.raw [x] v - d (A.bridge [x] v) - diff A.bridge [x] v) = 0 := by
  have e : extend (A.bridge [x]) (faces v) = 0 := by
    suffices h : extend (A.bridge [x]) (faces v) =
        (0 : Chain X →ₗ[ℚ] Chain G) (faces v) by simpa using h
    refine on_words _ _ ?_ _
    intro t
    simp [bridge]
  rw [diff, e]
  simp [bridge, raw, faces, A.mix_single hx]

theorem long_side {u : List X} (hu : 2 ≤ u.length) (v : List X) :
    A.raw u v - d (A.bridge u v) - diff A.bridge u v =
        A.mixL (b v) (A.corrected u - d (A.h u)) := by
  have ne : u ≠ [] := by rintro rfl; simp at hu
  have e : extend (fun a => A.bridge a v) (faces u) =
      A.mixL (b v) (extend A.h (faces u)) := by
    refine (over_faces u).ext _ ((A.mixL (b v)).comp (extend A.h)) ?_
    intro t ht
    have nt : t ≠ [] := by
      intro nil
      have l := ht.2
      rw [nil, List.length_nil] at l
      omega
    simp [bridge, nt]
  have e' : extend (A.bridge u) (faces v) = A.mixL (faces v) (A.h u) := by
    rw [← mix_swap]
    refine on_words _ _ ?_ _
    intro t
    simp [bridge, ne, mix_swap]
  rw [diff, e, e', raw, bridge, ite_eq_right ne, A.mix_d (A.h_len u), d_b,
    sign_next, neg_smul, corrected, map_sub, map_sub]
  abel

theorem split_identity {w u v : List X} (nd : w.Nodup) (big : 2 ≤ w.length)
    (part : Split w u v) :
    coin (A.raw u v - d (A.bridge u v) - diff A.bridge u v) =
      (if v = [] then coin (A.remain u) else 0) -
        (if u = [] then coin (A.inp v) else 0) := by
  by_cases nil : u = []
  · subst u
    have nv : v ≠ [] := by
      intro nil
      have sz := part.size
      simp [nil] at sz
      omega
    simp [nv, zero_side]
  by_cases endv : v = []
  · subst v
    have bu : 2 ≤ u.length := by have := part.size; simp at this; omega
    rw [long_side A bu, mix_nil, map_sub, ← Wreath.transfer_d]
    simp [nil, remain]
  rw [ite_eq_right endv, ite_eq_right nil, sub_zero]
  by_cases hu : 2 ≤ u.length
  · obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil v endv
    have disj : ∀ a ∈ v, a ∉ u := fun a ha h => part.disjoint a h ha
    have fill := A.h_fills (nd.sublist part.first) hu ⟨j,disj j hj⟩
    rw [long_side A hu, map_sub, map_sub, sub_eq_zero]
    exact A.mix_desc nil disj (A.corrected_in _) (A.in_d (A.h_in _)) fill.symm
  have len : u.length = 1 := by
    have h := List.length_pos_of_ne_nil nil
    omega
  match u with
  | [] => simp at len
  | [i] => exact A.single_side (part.disjoint i (by simp))
  | _::_::_ => simp at len

end BeilinsonSoule.Bar.Matching
