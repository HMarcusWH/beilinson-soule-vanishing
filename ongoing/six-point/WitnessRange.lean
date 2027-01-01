import Simultaneous
import TopLayer
import ThreeCycle
import MixedFaces

/-!
A rational support cutoff from the diagonal equation. The price below
depends only on degree and support. All the fillings in the short range
are already over the original field.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.Elimination

namespace WeightProof.WitnessRange

open Growth Simultaneous

variable {F : Type} [Field F] {w m d : ℕ} {u : d ≤ wedgeRank d}
    {z : Chain (SquareGL F d)} {a : Chain (SquareGL F d × SquareGL F d)}
    {b : Chain (SquareGL F (wedgeRank d))}

def price (d m : ℕ) :=
  max (ThreeCycle.bound d) (max (m * KernelPrism.price 2 d) (m + (m + m * (d+2)) * Degenerate.price d))

/-- The diagonal projection and cone arguments isolate the following
necessary conditions for failure of the explicit bound. -/
theorem obstruction (hd : d = 2*(w+1)) (hw : 0 < w)
    (ht : Test u w z a b) (hs : z.support.card + a.support.card + b.support.card ≤ m)
    (h : ¬ Filled d (price d m) z) :
    4 ≤ z.support.card ∧ bd b ≠ 0 ∧ ¬ Diagonal.Gap d a ∧
    (∃ t ∈ z.support, d < (entries t).card) ∧
    6*(w+1) ≤ a.support.card ∧ 6*(w+1)+5 ≤ m := by
  have hc : z ∈ Cycle _ d := ⟨ht.1, ht.2.2.2.1⟩
  have hz : z.support.card ≤ m := by omega
  have hm : z.support.card ≤ m + m * (d+2) := hz.trans (Nat.le_add_right ..)
  have hn : 4 ≤ z.support.card := by
    by_contra! hsmall
    obtain ⟨v, hv, e, hk⟩ := ThreeCycle.fill (by omega) ⟨w+1, by omega⟩ hc (by omega)
    exact h ⟨v, hv, e, hk.trans (le_max_left ..)⟩
  have hb : bd b ≠ 0 := by
    intro he
    obtain ⟨v, hv, e, hk⟩ := Range.closed_exterior hd hw ht he
    exact h ⟨v, hv, e, hk.trans (le_max_of_le_right
      (le_max_of_le_left (Nat.mul_le_mul_right _ hz)))⟩
  have ng : ¬ Diagonal.Gap d a := by
    intro hg
    obtain ⟨v, hv, e, hk⟩ := Diagonal.fill_of_gap hc ht.2.1 ht.2.2.2.2.1 hg
    exact h ⟨v, hv, e, hk.trans (le_max_of_le_right (le_max_of_le_right
      (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hm))))⟩
  have ex : ∃ t ∈ z.support, d < (entries t).card := by
    by_contra! he
    obtain ⟨v, hv, e, hk⟩ := Degenerate.fill hc he
    exact h ⟨v, hv, e, hk.trans (le_max_of_le_right (le_max_of_le_right
      ((Nat.mul_le_mul_right _ hm).trans (Nat.le_add_left ..))))⟩
  have ha : 6*(w+1) ≤ a.support.card := by
    subst d
    by_contra! hlt
    obtain ⟨v, hv, e, hk⟩ := TopLayer.fill (by omega) hc ht.2.1 ht.2.2.2.2.1 hlt
    have ha' : a.support.card ≤ m := by omega
    exact h ⟨v, hv, e, hk.trans (le_max_of_le_right (le_max_of_le_right
      (Nat.add_le_add ha' (Nat.mul_le_mul_right _
        (Nat.add_le_add hz (Nat.mul_le_mul_right _ ha'))))))⟩
  have nb : b ≠ 0 := fun e => hb (by rw [e, map_zero])
  have := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr nb)
  exact ⟨hn, hb, ng, ex, ha, by omega⟩

/-- The equality case at the first weight. Twelve terms would all
be mixed, but then the three copies of each cycle term and a necessary
intermediate level require strictly more than twelve terms. -/
theorem twelve_diagonal {u : 4 ≤ wedgeRank 4}
    {x : Chain (SquareGL F 4)} {y : Chain (SquareGL F 4 × SquareGL F 4)}
    {t : Chain (SquareGL F (wedgeRank 4))}
    (h : Test u 1 x y t) (hs : x.support.card + y.support.card + t.support.card ≤ m)
    (hy : y.support.card ≤ 12) : Filled 4 (price 4 m) x := by
  by_contra hn
  obtain ⟨hx, _, ng, _⟩ := obstruction (d := 4) (w := 1) (u := u) rfl (by decide) h hs hn
  have hc : x ∈ Cycle _ 4 := ⟨h.1, h.2.2.2.1⟩
  have heavy (i : Fin 3) : 2+2 ≤ (TopLayer.mixedLayer y i (2*2)).card := by
    by_contra hsmall
    have hp : ∀ s ∈ y.support, Diagonal.large i (4+1) s →
        ∀ x ∈ entries s, ∀ u ∈ entries s, Diagonal.same i x u := by
      intro s hsy hl
      by_contra hm
      exact hsmall (TopLayer.thick le_rfl h.2.1 h.2.2.2.2.1 hsy hl hm)
    obtain ⟨v,hv,e,k⟩ := Sharp.fill_pure (by decide) hc h.2.1 h.2.2.2.2.1 hp
    have hm : y.support.card ≤ m := by omega
    exact hn ⟨v,hv,e,k.trans (le_max_of_le_right (le_max_of_le_right
      (Nat.add_le_add hm (Nat.mul_le_mul_right _
        (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hm))))))⟩
  have sat := TopLayer.saturated (q := 2) le_rfl h.2.1 heavy hy
  have := MixedFaces.short hc h.2.1 h.2.2.2.2.1 ng sat hy
  omega

/-- Weight two, through total support seventeen. -/
theorem seventeen {u : 4 ≤ wedgeRank 4}
    {x : Chain (SquareGL F 4)} {y : Chain (SquareGL F 4 × SquareGL F 4)}
    {t : Chain (SquareGL F (wedgeRank 4))}
    (h : Test u 1 x y t) (hs : x.support.card + y.support.card + t.support.card ≤ m)
    (hm : m ≤ 17) : Filled 4 (price 4 m) x := by
  by_contra hn
  obtain ⟨hx, hb, _⟩ := obstruction (d := 4) (w := 1) (u := u) rfl (by decide) h hs hn
  have nb : t ≠ 0 := fun e => hb (by rw [e, map_zero])
  have := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr nb)
  exact hn (twelve_diagonal h hs (by omega))

/-- At each weight the total rational support can grow linearly
with the weight. No integrality or coefficient bound is needed. -/
theorem short (hd : d = 2*(w+1)) (hw : 0 < w)
    (ht : Test u w z a b) (hs : z.support.card + a.support.card + b.support.card ≤ m)
    (hm : m ≤ 6*(w+1)+4) : Filled d (price d m) z := by
  by_contra h
  have := (obstruction hd hw ht hs h).2.2.2.2.2
  omega

theorem logarithmic (w : ℕ) (hw : 0 < w) (m : ℕ) (hm : m ≤ 6*(w+1)+4) :
    Logarithmic (pad w hw) w m := by
  obtain ⟨Q, hQ⟩ := Threshold.eventual (degree w) (price (degree w) m)
    (by unfold degree; omega)
  refine ⟨Q, fun F _ _ hsize z a b ht hs => ?_⟩
  obtain ⟨v, hv, e, hc⟩ := extend_fill (short rfl hw ht hs hm)
  exact ⟨v, hv, e, (Nat.cast_le.mpr hc).trans (hQ _ hsize)⟩

/-- The first previously unresolved support profile. Either of the first
two sizes gives an independent filling, so there is no restriction on
the third size or on the coefficients. -/
theorem three_nine_one {u : 4 ≤ wedgeRank 4}
    {x : Chain (SquareGL F 4)} {y : Chain (SquareGL F 4 × SquareGL F 4)}
    {t : Chain (SquareGL F (wedgeRank 4))}
    (h : Test u 1 x y t) (hs : x.support.card ≤ 3 ∨ y.support.card ≤ 9) :
    Filled 4 (max (ThreeCycle.bound 4)
      (9 + (x.support.card + 9 * 6) * Degenerate.price 4)) x := by
  have hc : x ∈ Cycle _ 4 := ⟨h.1, h.2.2.2.1⟩
  rcases hs with hx | hy
  · obtain ⟨v, hv, e, k⟩ := ThreeCycle.fill le_rfl (by decide) hc hx
    exact ⟨v, hv, e, k.trans (le_max_left ..)⟩
  obtain ⟨v, hv, e, k⟩ := TopLayer.fill (q := 2) le_rfl hc h.2.1 h.2.2.2.2.1 (by omega)
  exact ⟨v, hv, e, k.trans (le_max_of_le_right (Nat.add_le_add hy (Nat.mul_le_mul_right _
    (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ hy)))))⟩

theorem log_seventeen (w : ℕ) (hw : 0 < w) (m : ℕ) (hm : m ≤ 17) :
    Logarithmic (pad w hw) w m := by
  by_cases he : w = 1
  · subst w
    obtain ⟨Q,hQ⟩ := Threshold.eventual 4 (price 4 m) (by decide)
    refine ⟨Q, fun F _ _ hsize z a b ht hs => ?_⟩
    obtain ⟨v,hv,e,k⟩ := extend_fill (seventeen ht hs hm)
    exact ⟨v,hv,e,(Nat.cast_le.mpr k).trans (hQ _ hsize)⟩
  exact logarithmic w hw m (by omega)

theorem log_sixteen (w : ℕ) (hw : 0 < w) (m : ℕ) (hm : m ≤ 16) :
    Logarithmic (pad w hw) w m :=
  logarithmic w hw m (by omega)

theorem log_twelve (w : ℕ) (hw : 0 < w) (m : ℕ) (hm : m ≤ 12) :
    Logarithmic (pad w hw) w m :=
  logarithmic w hw m (by omega)

#print axioms obstruction
#print axioms twelve_diagonal
#print axioms seventeen
#print axioms short
#print axioms logarithmic
#print axioms three_nine_one
#print axioms log_seventeen
#print axioms log_sixteen
#print axioms log_twelve

end WeightProof.WitnessRange
