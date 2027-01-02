import RankLadder
import FrameExchange
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Perm.Subperm

/-!
General position allows the one extra mark without increasing the rank.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Matrix Module WeightProof.Polar

variable {F : Type} [Field F] {m : ℕ}


variable {K L : List (Vec F n)}

def General (L : List (Vec F n)) := ∀ K, K.Sublist L → K.length ≤ n → IndependentRows K

theorem general_small (h : L.length ≤ n) : General L ↔ IndependentRows L :=
  ⟨fun hL => hL _ (List.Sublist.refl _) h,fun hL _ hK _ => indep_sub hK hL⟩

theorem indep_perm (h : K.Perm L) (hl : IndependentRows L) : IndependentRows K :=
  ⟨h.nodup_iff.mpr hl.1,hl.2.mono (fun _ ha => h.mem_iff.mp ha)⟩

theorem general_perm (h : K.Perm L) (hl : General L) : General K := by
  intro J hJ hj
  obtain ⟨I,hi,hs⟩ := hJ.subperm.trans h.subperm
  exact indep_perm hi.symm (hl I hs (hi.length_eq.le.trans hj))

def arbitraryRows (F : Type) [Field F] (n : ℕ) : Design (Single F n) (Vec F n) where
  act := rowAct
  unit := row_one
  mult := row_mul
  good := General
  empty := (general_small (by simp)).mpr (vectors F n).empty
  transport L h a K hk he := by
    obtain ⟨I,hi,rfl⟩ := List.sublist_map_iff.mp hk
    exact indep_move I (h I hi (by simpa using he)) a
  sub hK h J hj := h J (hj.trans hK)
  turn := by
    intro L h
    apply general_perm _ h
    match L with
    | [] | [_] => exact List.Perm.refl _
    | a::b::t => exact List.Perm.swap _ _ _

theorem general_ordered (F : Type) [Field F] (n : ℕ) : Ordered (arbitraryRows F n) :=
  fun h => general_perm h

theorem general_room (F : Type) [Field F] [Infinite F] (hn : 0 < n) :
    room (arbitraryRows F n) n := by
  intro S
  let T := S.biUnion fun L => L.sublists.toFinset
  obtain ⟨a,ha⟩ := rows_room F (by omega : n-1 < n) T
  refine ⟨a,fun L hL hl _ => ?_⟩
  change General (a::L)
  change General L at hl
  intro J hJ hj
  cases hJ with
  | cons _ h => exact hl _ h hj
  | cons_cons _ h =>
    exact ha _ (Finset.mem_biUnion.mpr
      ⟨L,hL,List.mem_toFinset.mpr (List.mem_sublists.mpr h)⟩)
      (hl _ h (by simp at hj;omega)) (by simp at hj;omega)

theorem general_at (hp : p ≤ n) (L : List (Vec F n)) :
    Full (arbitraryRows F n) p L ↔ Full (vectors F n) p L := by
  exact ⟨fun h => ⟨(general_small (h.2.le.trans hp)).mp h.1,h.2⟩,
    fun h => ⟨(general_small (h.2.le.trans hp)).mpr h.1,h.2⟩⟩

theorem general_base (hp : p ≤ n) (hb : Base (vectors F n) p L) :
    Base (arbitraryRows F n) p L :=
  ⟨(general_at hp _).mpr hb.1,fun K hK => hb.2 K ((general_at hp _).mp hK)⟩

theorem general_swaps (F : Type) [Field F] (n : ℕ) : PartialExchanges (arbitraryRows F n) n := by
  intro p q hp hq he
  obtain ⟨A,hA,hp'⟩ := choose_axes (by omega : p ≤ n)
  subst p
  exact ⟨axes F A,general_base (by omega) (axes_base F hA),swap_standard F hA hp q⟩

#print axioms general_small
#print axioms indep_perm
#print axioms general_perm
#print axioms general_ordered
#print axioms general_room
#print axioms general_at
#print axioms general_base
#print axioms general_swaps

end WeightProof.Frame
