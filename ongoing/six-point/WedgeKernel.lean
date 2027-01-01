import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.PolyRep.Lambda
import Mathlib.Tactic.Ring

/-!
The kernel of the second exterior power in rank at least three. In
characteristic two the two possible scalar matrices coincide.
-/

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace WeightProof.WedgeKernel

variable {F : Type} [Field F] {n : ℕ}

private def minor (x : Mat F n) (i j a b : Fin n) : F :=
  x i a * x j b - x i b * x j a

private theorem minors (x : Mat F n) (hx : (PolyRep.wedge n).run x = 1)
    {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) :
    minor x i j a b = minor 1 i j a b := by
  have sorted {u v c d : Fin n} (hu : u < v) (hc : c < d) :
      minor x u v c d = minor 1 u v c d := by
    let p : WedgeIndex n := ⟨(u,v), hu⟩
    let q : WedgeIndex n := ⟨(c,d), hc⟩
    have e := PolyRep.wedge_entry x p q
    have f := PolyRep.wedge_entry (1 : Mat F n) p q
    rw [hx] at e
    rw [map_one] at f
    exact e.symm.trans f
  have rows {u v : Fin n} (h : u < v) :
      minor x u v a b = minor 1 u v a b := by
    rcases lt_or_gt_of_ne hab with h' | h'
    · exact sorted h h'
    have swap (y : Mat F n) : minor y u v a b = -minor y u v b a := by
      simp only [minor, neg_sub]
    rw [swap, sorted h h', ← swap]
  rcases lt_or_gt_of_ne hij with h | h
  · exact rows h
  have swap (y : Mat F n) : minor y i j a b = -minor y j i a b := by
    unfold minor
    ring
  rw [swap, rows h, ← swap]

private theorem third (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  have h : ({i,j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]
    exact lt_of_le_of_lt Finset.card_le_two hn
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨k, by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hk⟩

/-- All two-row minors agree with those of the identity. Expanding one
three-row relation forces the off-diagonal entries to vanish. -/
theorem sign (hn : 3 ≤ n) (g : SquareGL F n)
    (hg : g ∈ ((PolyRep.wedge n).gl F).ker) : g.val = 1 ∨ g.val = -1 := by
  let x := g.val
  have hx : (PolyRep.wedge n).run x = 1 :=
    congrArg Units.val (MonoidHom.mem_ker.mp hg)
  have off (k i : Fin n) (hki : k ≠ i) : x k i = 0 := by
    obtain ⟨j, hji, hjk⟩ := third hn i k
    have h : x k i * minor x i j i j =
        x i i * minor x k j i j + x j i * minor x i k i j := by
      unfold minor
      ring
    rw [minors x hx hji.symm hji.symm, minors x hx hjk.symm hji.symm,
      minors x hx hki.symm hji.symm] at h
    simpa [minor, Matrix.one_apply, hji, hji.symm, hki, hjk.symm] using h
  have prod (i j : Fin n) (hij : i ≠ j) : x i i * x j j = 1 := by
    simpa [minor, Matrix.one_apply, hij, hij.symm, off i j hij] using minors x hx hij hij
  have same (i j : Fin n) : x i i = x j j := by
    obtain ⟨k, hki, hkj⟩ := third hn i j
    exact (eq_inv_of_mul_eq_one_left (prod i k hki.symm)).trans
      (eq_inv_of_mul_eq_one_left (prod j k hkj.symm)).symm
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨j, hji, _⟩ := third hn i i
  have sq : x i i ^ 2 = 1 := by rw [pow_two, ← prod i j hji.symm, same j i]
  change x = 1 ∨ x = -1
  rcases sq_eq_one_iff.mp sq with h | h
  · left
    refine Matrix.ext fun a b => ?_
    by_cases hab : a = b
    · subst b
      simp only [Matrix.one_apply, ite_true, same a i, h]
    · simp [hab, off a b hab]
  · right
    refine Matrix.ext fun a b => ?_
    by_cases hab : a = b
    · subst b
      simp only [Matrix.neg_apply, Matrix.one_apply, ite_true, same a i, h]
    · simp [hab, off a b hab]

/-- At most two elements even over an infinite field. -/
theorem small (F : Type) [Field F] (n : ℕ) (hn : 3 ≤ n) :
    ∃ _ : Fintype (((PolyRep.wedge n).gl F).ker),
      Fintype.card (((PolyRep.wedge n).gl F).ker) ≤ 2 := by
  classical
  let S := ((PolyRep.wedge n).gl F).ker
  let f (g : S) : Bool := decide (g.val.val = 1)
  have inj : Function.Injective f := by
    intro x y he
    have h : x.val.val = 1 ↔ y.val.val = 1 := by
      simpa only [f, decide_eq_decide] using he
    apply Subtype.ext
    apply Units.ext
    by_cases hx : x.val.val = 1
    · exact hx.trans (h.mp hx).symm
    · exact ((sign hn x.val x.prop).resolve_left hx).trans
        ((sign hn y.val y.prop).resolve_left (mt h.mpr hx)).symm
  let t := Fintype.ofInjective f inj
  exact ⟨t, (Fintype.card_le_of_injective f inj).trans Fintype.card_bool.le⟩

#print axioms sign
#print axioms small

end WeightProof.WedgeKernel
