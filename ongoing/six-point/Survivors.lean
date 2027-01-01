import WitnessRange
import FaceCount
import Components
import Retraction

/-!
Two equivalent remaining tests. The finite-field version needs a single
support bound at each budget. The version over algebraic closures of
finitely generated fields needs only existence, with no numerical estimate.
Both apply just to integral circuits surviving explicit support tests.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open PolyRep SixPoint SixPoint.Elimination

namespace WeightProof.Survivors

open Growth Simultaneous

variable {F : Type} [Field F] {w m d : ℕ} {u : d ≤ wedgeRank d}
    {z : Chain (SquareGL F d)} {a : Chain (SquareGL F d × SquareGL F d)}
    {b : Chain (SquareGL F (wedgeRank d))}

def Cuttable {G : Type} [Group G] (d : ℕ) (z : Chain G) (a : Chain (G × G)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (label : Slat (G × G) → ι)
    (color : ι → Fin 3) (level : ι → ℕ),
    Components.Compatible label a ∧ Components.Covers label d z color ∧
      ∀ j, 2 ≤ level j ∧ level j ≤ d+1 ∧
        ∀ s ∈ (Components.part label a j).support, Diagonal.large (color j) (level j) s →
          Diagonal.large (color j) (level j + 1) s

def Cosets {G : Type} [Group G] (M : ℕ) (z : Chain G) : Prop :=
  ∃ (U : Subgroup G) (_ : Fintype U), Fintype.card U ≤ M ∧
    ∃ t ∈ Subgroup.normalizer (U : Set G), Coset.Covered U (raw z) t M

/-- Only finitely many weights per rational support budget. -/
def Window (m q : ℕ) : Prop := 3*q+7 ≤ m ∧ 11*q+14 ≤ 3*m

def Survives (w : ℕ) (z : Chain (SquareGL F d)) (a : Chain (SquareGL F d × SquareGL F d))
    (b : Chain (SquareGL F (wedgeRank d))) : Prop :=
  3 ≤ z.support.card ∧ d+2 ≤ 3*z.support.card ∧
  (∃ t ∈ z.support, d < (entries t).card) ∧
  3*(w+2) ≤ a.support.card ∧ ¬ Diagonal.Gap d a ∧ ¬ Cuttable d z a ∧
  bd b ≠ 0 ∧ (w = 3 → ¬ Retraction.Heads ((wedge d).gl F).range b) ∧
  ∀ u : d ≤ wedgeRank d, Retraction.Heads (SquareGL.pad F u).range b →
    ¬ Retraction.Consistent ((wedge d).gl F) (SquareGL.pad F u) z

def price (d m : ℕ) :=
  max (WitnessRange.price d m) ((m + m * (d+2)) * KernelPrism.price 2 d + m)

/-- The tests are simultaneous. In particular a missing coset size in each
of several separately labelled pieces can suffice even with no global gap. -/
theorem screen (hd : d = 2*(w+1)) (hw : 0 < w)
    (h : Test u w z a b) (hs : z.support.card + a.support.card + b.support.card ≤ m)
    (hn : ¬ Filled d (price d m) z) : Window m (w+1) ∧ Survives w z a b := by
  have hp : ¬ Filled d (WitnessRange.price d m) z := by
    rintro ⟨v, hv, e, k⟩
    exact hn ⟨v, hv, e, k.trans (le_max_left ..)⟩
  have hz : z ∈ Cycle _ d := ⟨h.1, h.2.2.2.1⟩
  obtain ⟨hz3, hb, ng, ⟨t, ht, he⟩, ha, hm⟩ := WitnessRange.obstruction hd hw h hs hp
  have fc := FaceCount.lower_bound (by omega) hz ht he
  have nb : b ≠ 0 := fun e => hb (by rw [e, map_zero])
  have := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr nb)
  refine ⟨⟨hm, by omega⟩, hz3, fc, ⟨t, ht, he⟩, ha, ng, ?_, hb, ?_, ?_⟩
  · rintro ⟨ι, fi, de, lab, col, lev, hl, hc, hg⟩
    obtain ⟨v, hv, e, k⟩ := Components.fill hz h.2.1 h.2.2.2.2.1 hl hc hg
    exact hp ⟨v, hv, e, k.trans (le_max_of_le_right (le_max_of_le_right
      (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega)))))⟩
  · rintro rfl hi
    obtain ⟨fin, hk⟩ := WedgeKernel.small F d (by omega)
    have eb := h.2.2.2.2.2
    have h0 : (d : ℤ) - 2^3 = 0 := by rw [hd]; decide
    rw [h0, Int.cast_zero, zero_smul, sub_zero] at eb
    obtain ⟨v, hv, e, k⟩ := Retraction.image_heads _ hk hz h.2.2.1 eb hi
    exact hn ⟨v, hv, e, k.trans (le_max_of_le_right (Nat.add_le_add (Nat.mul_le_mul_right _
      (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega)))) (by omega)))⟩
  · intro j hh hc
    have ne : (d : ℤ) - 2^w ≠ 1 := by
      subst d
      intro heq
      rcases Scalar.dichotomy w hw with h0 | h2
      · omega
      · rw [heq] at h2
        contradiction
    obtain ⟨v, hv, e, k⟩ := Retraction.aligned (Scalar.pad_injective F j) ne
      h.1 h.2.2.1 h.2.2.2.2.2 hh hc
    exact hn ⟨v, hv, e, k.trans (le_max_of_le_right (by omega))⟩

theorem log_outside (w : ℕ) (hw : 0 < w) (m : ℕ) (hm : ¬ Window m (w+1)) :
    Logarithmic (pad w hw) w m := by
  obtain ⟨Q, hQ⟩ := Threshold.eventual (degree w) (price (degree w) m)
    (by unfold degree; omega)
  refine ⟨Q, fun F _ _ hsize z a b ht hs => ?_⟩
  have hf : Filled (degree w) (price (degree w) m) z :=
    Classical.byContradiction fun hn => hm (screen rfl hw ht hs hn).1
  obtain ⟨v, hv, e, hc⟩ := extend_fill hf
  exact ⟨v, hv, e, (Nat.cast_le.mpr hc).trans (hQ _ hsize)⟩

abbrev Data (m w : ℕ) (hw : 0 < w) (F : Type) [Field F] :=
  Generator m (degree w) ((wedge (degree w)).gl F) (SquareGL.pad F (pad w hw))
    ((degree w : ℤ) - 2^w)

/-- Finite fields. The bound B is independent of the field and the
coefficient vector. Only the displayed integral circuits are tested. -/
def Remaining : Prop :=
  ∀ (m w : ℕ) (hw : 0 < w), Window m (w+1) →
    ∃ B, ∀ (F : Type) [Field F] [Finite F] z a b,
      Data m w hw F (z,a,b) → Survives w z a b →
      ¬ Restricted (degree w) m m z → ¬ Cosets m z →
      Filled (degree w) B (push (inc F (degree w)) z)

private theorem larger {G : Type} [Group G] {z : Chain G} {B C : ℕ}
    (h : Filled d B z) (e : B ≤ C) : Filled d C z := by
  obtain ⟨v, hv, he, hs⟩ := h
  exact ⟨v, hv, he, hs.trans e⟩

theorem support_iff : AllSupport ↔ Remaining := by
  constructor
  · intro h m w hw _
    obtain ⟨B, hB⟩ := h w hw m
    exact ⟨B, fun F _ _ z a b hx _ _ _ => hB F z a b hx.1 hx.2.1⟩
  intro h w hw m
  have hd : 2 ≤ degree w := by unfold degree; omega
  by_cases hwnd : Window m (w+1)
  · obtain ⟨B, hB⟩ := h m w hw hwnd
    obtain ⟨C, hC⟩ := restricted_bound (degree w) m m hd
    let k := max (max B C) (max (price (degree w) m) (Progression.bound (degree w) (m*m) m))
    refine ⟨m*k, fun F _ _ z a b ht hs => circuit_bound _ _ _ _ ?_ ht hs⟩
    intro x y v hx sx mx cx
    have hz : x ∈ Cycle _ (degree w) := ⟨hx.1, hx.2.2.2.1⟩
    have sm : x.support.card ≤ m := by omega
    by_cases hp : Filled (degree w) (price (degree w) m) x
    · exact larger (extend_fill hp) (le_max_of_le_right (le_max_left ..))
    by_cases hr : Restricted (degree w) m m x
    · exact larger (extend_fill (hC _ x hz sm hr)) (le_max_of_le_left (le_max_right ..))
    by_cases hc : Cosets m x
    · obtain ⟨U, fU, hU, t, hn, ht'⟩ := hc
      exact larger (extend_fill (Coset.fill_progression U hd hU hz sm hn ht'))
        (le_max_of_le_right (le_max_right ..))
    exact larger (hB F x y v ⟨hx, sx, mx, cx⟩ (screen rfl hw hx sx hp).2 hr hc)
      (le_max_of_le_left (le_max_left ..))
  · refine ⟨price (degree w) m, fun F _ _ z a b ht hs => extend_fill ?_⟩
    exact Classical.byContradiction fun hn => hwnd (screen rfl hw ht hs hn).1

theorem shared_iff : SharedMass ↔ Remaining := shared_iff_support.trans support_iff

theorem logarithmic (h : Remaining) : AllWeights := by
  intro w hw m
  exact eventual_of_uniform (by unfold degree; omega) (support_iff.mpr h w hw) m

/-- No numerical bound is needed here, even on the extension degree.
The excluded progressions, finite groups and abelian presentations may
have arbitrary finite sizes in this version. -/
def ClosedRemaining : Prop :=
  ∀ (m w : ℕ) (hw : 0 < w), Window m (w+1) →
    ∀ (k : Type) [Field k], Bounded.Generated k → ∀ z a b,
      Data m w hw (AlgebraicClosure k) (z,a,b) → Survives w z a b →
      (∀ M, ¬ Restricted (degree w) M M z) → (∀ M, ¬ Cosets M z) →
      z ∈ Boundary _ (degree w)

private theorem boundary {G : Type} [Group G] {x : Chain G} {B : ℕ} (h : Filled d B x) :
    x ∈ Boundary G d := by
  obtain ⟨v, hv, e, _⟩ := h
  exact ⟨v, hv, e⟩

private theorem generator_boundary (h : ClosedRemaining) (hw : 0 < w)
    (k : Type) [Field k] (hk : Bounded.Generated k) {x}
    (hx : Data m w hw (AlgebraicClosure k) x) : x.1 ∈ Boundary _ (degree w) := by
  obtain ⟨z, a, b⟩ := x
  change z ∈ Boundary _ (degree w)
  have hc : z ∈ Cycle _ (degree w) := ⟨hx.1.1, hx.1.2.2.2.1⟩
  have sm : z.support.card ≤ m := le_trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hx.2.1
  have hd : 2 ≤ degree w := by unfold degree; omega
  by_contra hn
  obtain ⟨hwnd, surv⟩ := screen rfl hw hx.1 hx.2.1 (fun hf => hn (boundary hf))
  refine hn (h m w hw hwnd k hk z a b hx surv ?_ ?_)
  · intro M hr
    obtain ⟨B, hB⟩ := restricted_bound (degree w) m M hd
    rcases hr with h1 | ⟨A, inst, f, y, v, hy, hv, e, sy, sv, he⟩ | h3
    · exact hn (boundary (hB _ _ hc sm (.inl h1)))
    · obtain ⟨C, hC⟩ := restricted_bound (degree w) (max m M) M hd
      exact hn (boundary (hC _ _ hc (sm.trans (le_max_left ..)) (.inr (.inl
        ⟨A, inst, f, y, v, hy, hv, e, sy.trans (le_max_right ..), sv.trans (le_max_right ..), he⟩))))
    · exact hn (boundary (hB _ _ hc sm (.inr (.inr h3))))
  · rintro M ⟨U, fU, hU, t, ht, hcov⟩
    exact hn (boundary (Coset.fill_progression U hd hU hc sm ht hcov))

theorem closed_iff : AllSupport ↔ ClosedRemaining := by
  constructor
  · intro h m w hw _ k inst hk z a b hx _ _ _
    exact Equivalence.closed_of_uniform (h w hw) _ z a b hx.1
  intro h w hw
  apply (Equivalence.uniform_iff_closed _ _).mpr
  apply Restriction.generated
  intro k inst hk z a b ht
  obtain ⟨T, g, f, _, hg, he⟩ := decompose ht le_rfl
  have eq := congrArg Prod.fst he
  simp only [Prod.fst_sum, Prod.smul_fst] at eq
  rw [eq]
  exact (Boundary ..).sum_mem fun i hi =>
    (Boundary ..).smul_mem _ (generator_boundary h hw k hk (hg i hi))

theorem logarithmic_of_closed (h : ClosedRemaining) : AllWeights :=
  logarithmic (support_iff.mp (closed_iff.mpr h))

#print axioms screen
#print axioms log_outside
#print axioms support_iff
#print axioms shared_iff
#print axioms logarithmic
#print axioms closed_iff
#print axioms logarithmic_of_closed

end WeightProof.Survivors
