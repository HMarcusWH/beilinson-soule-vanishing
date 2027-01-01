import FreshCircuits
import WitnessTransfer
import Scalar

/-!
Right coset labels for the two embeddings. At a coordinate outside the
padded block the exterior square of a coordinate torus takes every unit
value. Hence the exterior image meets infinitely many padded right cosets,
even after both maps are padded into a larger witness rank.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.Elimination PolyRep WeightProof.WitnessTransfer
open scoped Classical

namespace WeightProof.CosetColors

variable {G H : Type} [Group G] [Group H] {d : ℕ} {L J : G →* H}
  {c : ℤ} {z : Chain G} {a : Chain (G × G)} {b : Chain H}

/-- The different vertices on a cycle tuple land in distinct right cosets
of the second image under the first map. -/
def Separated (L J : G →* H) (z : Chain G) : Prop :=
  ∀ s ∈ z.support, ∀ x ∈ entries s, ∀ y ∈ entries s, L (x * y⁻¹) ∈ J.range → x = y

def view (J : G →* H) (g : H) : Set H := {k | k * g⁻¹ ∈ J.range}

private theorem agree (x y : G) : view J (L x) = view J (L y) ↔ L (x * y⁻¹) ∈ J.range := by
  rw [map_mul, map_inv]
  constructor
  · intro h
    change L x ∈ view J (L y)
    rw [← h]
    change L x * (L x)⁻¹ ∈ J.range
    rw [mul_inv_cancel]
    exact J.range.one_mem
  · intro h
    ext k
    change k * (L x)⁻¹ ∈ J.range ↔ k * (L y)⁻¹ ∈ J.range
    constructor
    · intro hx
      simpa only [mul_assoc, inv_mul_cancel_left] using J.range.mul_mem hx h
    · intro hy
      simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
        using J.range.mul_mem hy (J.range.inv_mem h)

private theorem cfg (hi : Set.Infinite (Set.range (view J ∘ L))) :
    Fresh.Config (view J ∘ L) := by
  constructor
  · intro S
    obtain ⟨_, ⟨g, rfl⟩, h⟩ := hi.exists_notMem_finset S
    exact ⟨g,h⟩
  intro g
  let e (S : Set H) := {k | k * (L g)⁻¹ ∈ S}
  refine ⟨e, ?_, ?_⟩
  · intro S T he
    ext k
    have hk := Set.ext_iff.mp he (k * L g)
    simpa [e] using hk
  intro x
  ext k
  simp [view, e, mul_assoc]

theorem disjoint (hd : 1 ≤ d) (hs : Separated L J z) (hc : Fresh.Good L d z) :
    Disjoint (push L z).support (push J z).support := by
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  obtain ⟨s, h, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := Slat.map L) (s := z) h₁)
  obtain ⟨t, _, he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := Slat.map J) (s := z) h₂)
  have he' := congrArg entries he
  rw [entries_map, entries_map] at he'
  have inc (x : G) (hx : x ∈ entries s) : L x ∈ J.range := by
    obtain ⟨y, _, ey⟩ := Finset.mem_image.mp
      (show L x ∈ (entries t).image J by rw [he']; exact Finset.mem_image_of_mem L hx)
    exact ⟨y, ey⟩
  have hh : (entries s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    refine hs s h x hx y hy ?_
    rw [map_mul, map_inv]
    exact J.range.mul_mem (inc x hx) (J.range.inv_mem (inc y hy))
  have hl := hc s h
  rw [entries_map] at hl
  exact hl.not_ge (Finset.card_image_le.trans (hh.trans hd))

private theorem separate (hj : Function.Injective J) (hi : Set.Infinite (Set.range (view J ∘ L)))
    (ht : Witness d L J c z a b) :
    ∃ z' a' b', Witness d L J c z' a' b' ∧ FreshCircuits.Clean d L z' a' b' ∧
      Separated L J z' ∧ z - z' ∈ Boundary G d := by
  obtain ⟨Z, A, B, h, hc, hgood, hb⟩ := FreshCircuits.colored (view J) hj (cfg hi) ht
  refine ⟨Z, A, B, h, hc, ?_, hb⟩
  intro s hs x hx y hy he
  have hlen : s.len = d := ((Finsupp.mem_supported _ _).mp h.1 hs).1
  have bound := entries_le s
  have hh := hgood s hs
  rw [entries_map] at hh
  have eq : ((entries s).image (view J ∘ L)).card = (entries s).card :=
    le_antisymm Finset.card_image_le (by omega)
  exact Finset.card_image_iff.mp eq hx hy ((agree x y).mpr he)

theorem rank_lt {r : ℕ} (hr : 4 ≤ r) : r < wedgeRank r := by
  let f : Fin (r+1) → WedgeIndex r := fun i =>
    if h : i.val + 1 < r then
      ⟨(⟨0, by omega⟩, ⟨i.val + 1, h⟩), Nat.succ_pos _⟩
    else ⟨(⟨1, by omega⟩, ⟨i.val + 3 - r, by omega⟩), by
      change 1 < i.val + 3 - r; omega⟩
  have inj : Function.Injective f := by
    intro i j h
    have e := congrArg (fun x : WedgeIndex r => (x.val.1.val, x.val.2.val)) h
    apply Fin.ext
    unfold f at e
    split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega
  change r + 1 ≤ Fintype.card (WedgeIndex r)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

variable (F : Type) [Field F] [Infinite F] {r n : ℕ} (u : r ≤ n) (v : wedgeRank r ≤ n)

theorem infinite (hr : 4 ≤ r) : Set.Infinite (Set.range
    (view (SquareGL.pad F u) ∘ liftWedge F v)) := by
  let k : Fin (wedgeRank r) := ⟨r,rank_lt hr⟩
  let p := (wedgeEquiv r).symm k
  let t := Torus.line F {p.val.1}
  have eq (x : Fˣ) : (liftWedge F v (t x)).val (k.castLE v) (k.castLE v) = (x : F) := by
    rw [liftWedge, MonoidHom.comp_apply, SquareGL.pad_val, Mat.pad_entry,
      dite_eq_left (show (k.castLE v).val < wedgeRank r ∧ (k.castLE v).val < wedgeRank r from
        ⟨k.isLt, k.isLt⟩)]
    change (wedge r).run (t x).val k k = _
    have h := wedge_entry (t x).val p p
    have h₁ : wedgeEquiv r p = k := Equiv.apply_symm_apply _ _
    have hn := ne_of_lt p.prop
    rw [h₁] at h
    rw [h]
    simp [t, Torus.entry, hn, hn.symm]
  have hi : Function.Injective (fun x => (view (SquareGL.pad F u) ∘ liftWedge F v) (t x)) := by
    intro x y he
    have hm := (agree (L := liftWedge F v) (J := SquareGL.pad F u) (t x) (t y)).mp he
    rw [← map_inv, ← map_mul] at hm
    obtain ⟨g, hg⟩ := hm
    have h := eq (x * y⁻¹)
    have hn : ¬ ((k.castLE v).val < r ∧ (k.castLE v).val < r) := fun h =>
      lt_irrefl _ h.1
    rw [← hg, SquareGL.pad_val, Mat.pad_entry, dite_eq_right hn, ite_eq_left rfl] at h
    exact mul_inv_eq_one.mp (Units.ext h.symm)
  have : Infinite Fˣ := by
    refine ⟨fun h => ?_⟩
    apply Set.infinite_univ (α := F)
    apply ((Set.finite_range (fun x : Fˣ => (x : F))).insert (0 : F)).subset
    intro x _
    by_cases hx : x = 0
    · exact .inl hx
    · exact .inr ⟨Units.mk0 x hx, rfl⟩
  exact (Set.infinite_range_of_injective hi).mono (Set.range_comp_subset_range t _)

theorem reduce (hr : 4 ≤ r) {z : Chain (SquareGL F r)}
    {a : Chain (SquareGL F r × SquareGL F r)} {b : Chain (SquareGL F n)}
    (ht : Witness d (liftWedge F v) (SquareGL.pad F u) c z a b) :
    ∃ z' a' b', Witness d (liftWedge F v) (SquareGL.pad F u) c z' a' b' ∧
      FreshCircuits.Clean d (liftWedge F v) z' a' b' ∧
      Separated (liftWedge F v) (SquareGL.pad F u) z' ∧ z - z' ∈ Boundary _ d :=
  separate (Scalar.pad_injective F u) (infinite F u v hr) ht

theorem reduce_wedge (u : r ≤ wedgeRank r) (hr : 4 ≤ r) {z : Chain (SquareGL F r)}
    {a : Chain (SquareGL F r × SquareGL F r)} {b : Chain (SquareGL F (wedgeRank r))}
    (ht : Witness d ((wedge r).gl F) (SquareGL.pad F u) c z a b) :
    ∃ z' a' b', Witness d ((wedge r).gl F) (SquareGL.pad F u) c z' a' b' ∧
      FreshCircuits.Clean d ((wedge r).gl F) z' a' b' ∧
      Separated ((wedge r).gl F) (SquareGL.pad F u) z' ∧ z - z' ∈ Boundary _ d := by
  have hi := infinite F u le_rfl hr
  rw [liftWedge, SquareGL.pad_refl, MonoidHom.id_comp] at hi
  exact separate (Scalar.pad_injective F u) hi ht

#print axioms disjoint
#print axioms rank_lt
#print axioms infinite
#print axioms reduce
#print axioms reduce_wedge

end WeightProof.CosetColors
