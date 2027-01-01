import ImageRange
import Singleton
import RepeatedExterior
import Simultaneous

/-!
Arbitrary total support with one exterior term, or bounded holonomy of
the face identifications on the exterior witness. Both tests retain
the original output rank.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open PolyRep SixPoint SixPoint.Elimination
open scoped Classical

namespace WeightProof.ExteriorCut

open Growth ImageRange Simultaneous

variable {F : Type} [Field F] {w d m : ℕ} {u : d ≤ wedgeRank d}
    {z : Chain (SquareGL F d)} {a : Chain (SquareGL F d × SquareGL F d)}
    {b : Chain (SquareGL F (wedgeRank d))}

private theorem carried {G H : Type} [Group G] [Group H] {f : G →* H}
    {x : Chain G} {s : Slat H} (hs : s ∈ (push f x).support) :
    ∀ g ∈ entries s, g ∈ f.range := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (show s ∈ (x.mapDomain (Slat.map f)).support from hs))
  rw [Diagonal.entries_map]
  intro y hy
  obtain ⟨g, _, he⟩ := Finset.mem_image.mp hy
  exact ⟨g, he⟩

/-- At every nonexceptional weight a fully distinct target word
requires a fully distinct face in the exterior boundary. -/
theorem distinct (hd : d = 2*(w+1)) (hw : 0 < w) (h : Test u w z a b)
    (hne : w ≠ 3) (hz : ∃ s ∈ z.support, d < (entries s).card) :
    ∃ t ∈ (bd b).support, d < (entries t).card := by
  subst d
  have hc := (Scalar.dichotomy w hw).resolve_left (mt (Scalar.zero_iff w).mp hne)
  by_contra! hb
  obtain ⟨s, hs, hi⟩ := hz
  exact hi.not_ge (RepeatedExterior.repeated (Scalar.pad_injective F u) hc
    h.2.2.2.2.2 hb s hs)

/-- Even at the zero coefficient, one exterior simplex and one
surviving distinct face suffice. -/
theorem one_face (h : Test u w z a b) (hd : 4 ≤ d)
    (he : ∃ t ∈ (bd b).support, d < (entries t).card)
    (hb : b.support.card ≤ 1) :
    Split u w 1 b := by
  by_cases hc : (d : ℤ) - 2^w = 0
  · have eq := h.2.2.2.2.2
    rw [hc, Int.cast_zero, zero_smul, sub_zero] at eq
    have hh := Singleton.heads ((wedge d).gl F).range ((wedge d).gl F).range hd h.2.2.1 hb
      (fun s hs => .inl (carried (f := (wedge d).gl F) (x := z) (eq ▸ hs))) he
    exact .inl (Overlap.represented h.2.2.1 hb (hh.elim id id))
  have hh (s) (hs : s ∈ (bd b).support) :
      (∀ x ∈ entries s, x ∈ ((wedge d).gl F).range) ∨
      (∀ x ∈ entries s, x ∈ (SquareGL.pad F u).range) := by
    rw [h.2.2.2.2.2] at hs
    rcases Finset.mem_union.mp (Finsupp.support_sub hs) with hl | hj
    · exact .inl (carried hl)
    · exact .inr (carried (Finsupp.support_smul hj))
  rcases Singleton.heads _ _ (by omega) h.2.2.1 hb hh he with hl | hj
  · exact .inl (Overlap.represented h.2.2.1 hb hl)
  · apply padded _ (Overlap.represented h.2.2.1 hb hj)
    exact hc

/-- For one exterior term the split follows from the equations alone,
provided a target word has distinct entries and the coefficient is nonzero. -/
theorem single_split (hd : d = 2*(w+1)) (hw : 0 < w) (h : Test u w z a b)
    (hne : w ≠ 3) (hz : ∃ s ∈ z.support, d < (entries s).card)
    (hb : b.support.card ≤ 1) :
    Split u w 1 b := by
  exact one_face h (by omega) (distinct hd hw h hne hz) hb

/-- No prescribed cap on the cycle or diagonal witness. This one
bound works over all finite fields at the given budget. -/
theorem single (w : ℕ) (hw : 4 ≤ w) (m : ℕ) :
    ∃ B, ∀ (F : Type) [Field F] (z : Chain (SquareGL F (degree w))) a b,
      Test (pad w (by omega)) w z a b → z.support.card ≤ m → a.support.card ≤ m →
      b.support.card ≤ 1 → Filled (degree w) B (push (inc F (degree w)) z) := by
  obtain ⟨B,hB⟩ := uniform (degree w) (m+1) (by unfold degree; omega) (pad w (by omega))
  refine ⟨max B (m * Degenerate.price (degree w)), ?_⟩
  intro F inst z a b ht sz sa hb
  by_cases hz : ∃ s ∈ z.support, degree w < (entries s).card
  · have hs := mono (single_split rfl (by omega) ht (by omega) hz hb) (Nat.le_add_left 1 m)
    obtain ⟨v,hv,e,k⟩ := hB F _ (algebraMap F (AlgebraicClosure F)) w z a b ht
      (by omega) (by omega) hs
    exact ⟨v,hv,e,k.trans (le_max_left ..)⟩
  push Not at hz
  obtain ⟨v,hv,e,k⟩ := Degenerate.fill ⟨ht.1, ht.2.2.2.1⟩ hz
  exact extend_fill ⟨v,hv,e,k.trans (le_max_of_le_right (Nat.mul_le_mul_right _ sz))⟩

/-- A finite subgroup carrying the differences of path labels can lie
in either image at a nonzero coefficient. No bound on the number of
edges, paths, or components is needed. -/
theorem paths (h : Test u w z a b) (hz : z ≠ 0)
    (hc : Circuit d ((wedge d).gl F) (SquareGL.pad F u) ((d : ℤ) - 2^w) z a b)
    (U : Subgroup (SquareGL F (wedgeRank d))) [Fintype U]
    (hu : U ≤ ((wedge d).gl F).range ∨
      ((d : ℤ) - 2^w ≠ 0 ∧ U ≤ (SquareGL.pad F u).range))
    (hh : Gauge.Holonomy b U) :
    Split u w (b.support.card * Fintype.card U) b := by
  rcases hu with hu | ⟨ne, hu⟩
  · exact .inl (Gauge.paths U hu h.2.2.1 (Gauge.reachable h.2.2.1 hc hz) hh)
  · exact padded ne (Gauge.circuit U hu h.2.2.1 hc hz hh)

#print axioms distinct
#print axioms one_face
#print axioms single_split
#print axioms single
#print axioms paths

end WeightProof.ExteriorCut
