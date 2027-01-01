import PaintFree

/-!
For lists in general position the first basis determines a center. There is no upper bound on the number of marks.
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

theorem room_all (F : Type) [Field F] [Infinite F] (hn : 0 < n) (d : ℕ) :
    room (arbitraryRows F n) d := by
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

def reference (F : Type) [Field F] (n : ℕ) := axes F (List.finRange n)

theorem reference_base (F : Type) [Field F] (n : ℕ) :
    Base (arbitraryRows F n) n (reference F n) := by
  refine general_base le_rfl ?_
  simpa only [List.length_finRange,reference] using axes_base F (List.nodup_finRange n)

theorem reference_inj (u v : Single F n)
    (he : move (arbitraryRows F n) u (reference F n) =
      move (arbitraryRows F n) v (reference F n)) : u = v := by
  have hh : u*v⁻¹ ∈ fixers (vectors F n) (reference F n) := by
    change move (arbitraryRows F n) (u*v⁻¹) _ = _
    rw [move_mul,he,← move_mul,mul_inv_cancel,move_one]
  have hu : u*v⁻¹ = 1 := by
    apply Units.ext
    ext i j
    exact (fixed_rows _ _).mp hh i (List.mem_finRange i) j
  exact mul_inv_eq_one.mp hu

theorem general_centered (F : Type) [Field F] (hn : n ≤ p) :
    Centered (arbitraryRows F n) p := by
  let B := arbitraryRows F n
  let I := reference F n
  have he (K : List (Vec F n)) (hk : Full B p K) : ∃ u, move B u I = K.take n := by
    refine (reference_base _ _).2 _ ⟨B.sub (List.take_sublist n K) hk.1,?_⟩
    rw [List.length_take,hk.2,min_eq_left hn]
  let c (K : List (Vec F n)) := if hk : Full B p K then (he K hk).choose else 1
  have hc (K : List (Vec F n)) (hk : Full B p K) : move B (c K) I = K.take n := by
    rw [show c K = _ from dite_eq_left hk]
    exact (he K hk).choose_spec
  refine ⟨c,fun K hk u => reference_inj _ _ ?_⟩
  change move B _ I = move B _ I
  rw [move_mul,hc K hk,hc _ (move_full B hk u)]
  simp only [move,List.map_take]

theorem general_rise (F : Type) [Field F] (n d : ℕ) :
    CanRise (arbitraryRows F n) d := by
  intro p q hp _ _
  rcases le_total n p with h|h
  · exact .inr (general_centered F h)
  obtain ⟨A,hA,hp'⟩ := choose_axes h
  subst p
  exact .inl ⟨axes F A,general_base h (axes_base F hA),swap_standard F hA hp q⟩

#print axioms room_all
#print axioms reference_base
#print axioms reference_inj
#print axioms general_centered
#print axioms general_rise

end WeightProof.Frame
