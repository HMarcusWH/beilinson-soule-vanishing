import WitnessRange
import FaceCount
import Components
import ExteriorCut
import ZeroExterior
import Orbit
import Fifteen
import Harmonic
import OrbitTail
import FullFaces
import CosetColors
import SubgroupLayers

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
open scoped Classical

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
def Window (m q : ℕ) : Prop :=
  22 ≤ m ∧ 4*q+14 ≤ m ∧ 7*q+5 ≤ m ∧ 8*q+2 ≤ m ∧ Harmonic.bound q 2 + max 4 (q+1) + 2 ≤ m

def Dense {G : Type} [Group G] (d : ℕ) (a : Chain (G × G)) : Prop :=
  ∀ i, ∃ s ∈ a.support, Diagonal.large i (d+1) s ∧ d < (TopLayer.neighbors a i d s).card * 2

def Survives (w : ℕ) (z : Chain (SquareGL F d)) (a : Chain (SquareGL F d × SquareGL F d))
    (b : Chain (SquareGL F (wedgeRank d))) : Prop :=
  4 ≤ z.support.card ∧ d+2 ≤ 3*z.support.card ∧
  (∃ t ∈ z.support, d < (entries t).card) ∧
  6*(w+1) ≤ a.support.card ∧ Dense d a ∧ ¬ Diagonal.Gap d a ∧ ¬ Cuttable d z a ∧
  2*d+8 ≤ a.support.card ∧ 7*(w+1)-1 ≤ a.support.card ∧
  Harmonic.bound (w+1) 2 ≤ a.support.card ∧
  w+2 ≤ (z.support.filter (Diagonal.count d)).card ∧
  (∀ i k, 2 ≤ k → k ≤ d+1 → ∃ s ∈ a.support, FullFaces.crossing d k i s) ∧
  (w ≠ 3 → 2 ≤ b.support.card ∧ ∀ j : d ≤ wedgeRank d,
    ¬ PrivateFace.Isolated d (SquareGL.pad F j) b ∧
    d+3 ≤ 3*(PrivateFace.part (SquareGL.pad F j) b).card ∧
    (b.support.card ≤ 2 → ∀ t ∈ b.support, ∀ x ∈ entries t, x ∈ (SquareGL.pad F j).range)) ∧
  (∃ t ∈ (bd b).support, d < (entries t).card) ∧
  (∀ j : d ≤ wedgeRank d, ¬ Relabel.Test d ((wedge d).gl F) (SquareGL.pad F j)
    ((d : ℤ) - 2^w) z b) ∧
  bd b ≠ 0 ∧ (w = 3 → ¬ Retraction.Heads ((wedge d).gl F).range b) ∧
  ∀ u : d ≤ wedgeRank d, Retraction.Heads (SquareGL.pad F u).range b →
    ¬ Retraction.Consistent ((wedge d).gl F) (SquareGL.pad F u) z

def price (d m : ℕ) :=
  max (WitnessRange.price d m) (max ((m + m * (d+2)) * KernelPrism.price 2 d + m)
    (max (ZeroExterior.cost d m 2 (m * Degenerate.price d)) (ThreeCycle.bound d + 2*m +
      (m + m*(d+2))*Degenerate.price d)))

/-- The tests are simultaneous. In particular a missing coset size in each
of several separately labelled pieces can suffice even with no global gap. -/
theorem screen (hd : d = 2*(w+1)) (hw : 0 < w)
    (h : Test u w z a b) (hs : z.support.card + a.support.card + b.support.card ≤ m)
    (hn : ¬ Filled d (price d m) z) : Survives w z a b := by
  have hp : ¬ Filled d (WitnessRange.price d m) z := by
    rintro ⟨v, hv, e, k⟩
    exact hn ⟨v, hv, e, k.trans (le_max_left ..)⟩
  have hz : z ∈ Cycle _ d := ⟨h.1, h.2.2.2.1⟩
  obtain ⟨hz4, hb, ng, ⟨t, ht, he⟩, ha, _⟩ := WitnessRange.obstruction hd hw h hs hp
  have fc := FaceCount.lower_bound (by omega) hz ht he
  refine ⟨hz4, fc, ⟨t, ht, he⟩, ha, ?_, ng, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hb, ?_, ?_⟩
  · intro i
    by_contra! hsmall
    obtain ⟨v, hv, e, k⟩ := TopLayer.fill_sparse (by omega) hz h.2.1 h.2.2.2.2.1 hsmall
    have sa : a.support.card ≤ m := by omega
    exact hp ⟨v, hv, e, k.trans (le_max_of_le_right (le_max_of_le_right
      (Nat.add_le_add sa (Nat.mul_le_mul_right _
        (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ sa))))))⟩
  · rintro ⟨ι, fi, de, lab, col, lev, hl, hc, hg⟩
    obtain ⟨v, hv, e, k⟩ := Components.fill hz h.2.1 h.2.2.2.2.1 hl hc hg
    exact hp ⟨v, hv, e, k.trans (le_max_of_le_right (le_max_of_le_right
      (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega)))))⟩
  · by_contra! hsmall
    obtain ⟨v,hv,e,k⟩ := Fifteen.fill (by omega) ⟨w+1,by omega⟩ hz h.2.1
      h.2.2.2.2.1 hsmall
    exact hn ⟨v,hv,e,k.trans (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (Nat.add_le_add (Nat.add_le_add le_rfl (by omega))
        (Nat.mul_le_mul_right _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega))))))))⟩
  · subst d
    by_contra! hsmall
    obtain ⟨v,hv,e,k⟩ := Seven.fill (q := w+1) (by omega) hz h.2.1 h.2.2.2.2.1 hsmall
    exact hp ⟨v,hv,e,k.trans (le_max_of_le_right (le_max_of_le_right
      (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _
        (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega)))))))⟩
  · subst d
    by_contra! hsmall
    obtain ⟨v,hv,e,k⟩ := Harmonic.general (q := w+1) (by omega) hz h.2.1 h.2.2.2.2.1 hsmall
    exact hp ⟨v,hv,e,k.trans (le_max_of_le_right (le_max_of_le_right
      (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _
        (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega)))))))⟩
  · have := EvenFaces.lower_bound (by omega) ⟨w+1,by omega⟩ hz ht he
    omega
  · intro i j hj hle
    by_contra! hsmall
    obtain ⟨v,hv,e,k⟩ := FullFaces.fill hj hle hz h.2.1 h.2.2.2.2.1 hsmall
    exact hp ⟨v,hv,e,k.trans (le_max_of_le_right (le_max_of_le_right
      (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _
        (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega)))))))⟩
  · intro hw3
    have hc : 2 ≤ ((d : ℤ) - 2^w).natAbs := by
      rw [hd]
      exact (Scalar.dichotomy w hw).resolve_left (mt (Scalar.zero_iff w).mp hw3)
    refine ⟨?_, fun j => ⟨?_,?_,?_⟩⟩
    · by_contra! hsmall
      obtain ⟨v,hv,e,k⟩ := Orbit.single (by omega) ⟨w+1, by omega⟩
        (Scalar.pad_injective F u) hc h.2.2.1 h.2.2.2.2.2 (by omega)
      exact hn ⟨v,hv,e,k.trans (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (by omega))))⟩
    · intro hi
      exact he.not_ge (PrivateFace.repeated_of_isolated (by omega) (Scalar.pad_injective F j)
        hc h.2.2.1 h.2.2.2.2.2 hi _ ht)
    · by_contra! hsmall
      exact he.not_ge (PrivateFace.repeated (by omega) ⟨w+1,by omega⟩ (Scalar.pad_injective F j)
        hc h.2.2.1 h.2.2.2.2.2 hsmall _ ht)
    · intro hsmall s hs' x hx
      by_contra hh
      obtain ⟨v,hv,e,k⟩ := OrbitPair.pair (by omega) ⟨w+1,by omega⟩ (Scalar.pad_injective F j)
        hc hz h.2.2.1 h.2.2.2.2.2 hsmall ⟨s,hs',fun h => hh (h x hx)⟩
      exact hn ⟨v,hv,e,k.trans (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _
          (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega))))))))⟩
  · by_cases hw3 : w = 3
    · by_contra! hrep
      have eb := h.2.2.2.2.2
      have h0 : (d : ℤ) - 2^w = 0 := by rw [hd, hw3]; decide
      rw [h0, Int.cast_zero, zero_smul, sub_zero] at eb
      obtain ⟨fin,hk⟩ := WedgeKernel.small F d (by omega)
      obtain ⟨v,hv,e,k⟩ := ZeroExterior.repeated _ hk hz
        (show z.support.card ≤ m by omega) eb hrep
      exact hn ⟨v,hv,e,k.trans (le_max_of_le_right (le_max_of_le_right (le_max_left ..)))⟩
    exact ExteriorCut.distinct hd hw h hw3 ⟨t, ht, he⟩
  · intro j hr
    obtain ⟨v,hv,e,k⟩ := Relabel.sharp hz h.2.2.1 h.2.2.2.2.2 hr
    exact hp ⟨v,hv,e,k.trans (le_max_of_le_right (le_max_of_le_right
      (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega)))))⟩
  · rintro rfl hi
    obtain ⟨fin, hk⟩ := WedgeKernel.small F d (by omega)
    have eb := h.2.2.2.2.2
    have h0 : (d : ℤ) - 2^3 = 0 := by rw [hd]; decide
    rw [h0, Int.cast_zero, zero_smul, sub_zero] at eb
    obtain ⟨v, hv, e, k⟩ := Retraction.image_heads _ hk hz h.2.2.1 eb hi
    exact hn ⟨v, hv, e, k.trans (le_max_of_le_right (le_max_of_le_left (Nat.add_le_add (Nat.mul_le_mul_right _
      (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega)))) (by omega))))⟩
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

/-- Failure of either known exterior projection. The budget counts
raw representatives and may exceed the original support budget. -/
def Outside (u : d ≤ wedgeRank d) (w M : ℕ) (b : Chain (SquareGL F (wedgeRank d))) : Prop :=
  7 ≤ d → ¬ ImageRange.Split u w M b

def allowance (m : ℕ) := m*m + m + 1

theorem window (hd : d = 2*(w+1)) (hw : 0 < w)
    (ht : Test u w z a b) (hs : z.support.card + a.support.card + b.support.card ≤ m)
    (surv : Survives w z a b) (out : Outside u w (allowance m) b) :
    Window m (w+1) := by
  obtain ⟨hz, hf, _, ha, _, _, _, h15, h7, hharm, hz', _, h1, he, _, hb, _⟩ := surv
  have hh := hz'.trans (Finset.card_filter_le ..)
  have nb : b ≠ 0 := fun e => hb (by rw [e, map_zero])
  have := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr nb)
  have h2 : 4 ≤ w+1 → 2 ≤ b.support.card := by
    intro hq
    by_contra! hsmall
    exact out (by omega) (ImageRange.mono
      (ExteriorCut.one_face ht (by omega) he (by omega)) (by unfold allowance; omega))
  unfold Window
  by_cases hw3 : w = 3
  · have := h2 (by omega)
    omega
  have := (h1 hw3).1
  omega

/-- At fixed input size the field-independent bound here leaves only
triples that resist both the group-chain and exterior tests. -/
theorem finite_screen (w m : ℕ) (hw : 0 < w) :
    ∃ B, ∀ (F : Type) [Field F] (z : Chain (SquareGL F (degree w))) a b,
      Test (pad w hw) w z a b → z.support.card + a.support.card + b.support.card ≤ m →
      ¬ Filled (degree w) B (push (inc F (degree w)) z) →
      Window m (w+1) ∧ Survives w z a b ∧ Outside (pad w hw) w (allowance m) b := by
  have cover : ∃ B, ∀ (F : Type) [Field F] (z : Chain (SquareGL F (degree w))) a b,
      Test (pad w hw) w z a b → z.support.card + a.support.card + b.support.card ≤ m →
      7 ≤ degree w → ImageRange.Split (pad w hw) w (allowance m) b →
      Filled (degree w) B (push (inc F (degree w)) z) := by
    by_cases h : 7 ≤ degree w
    · obtain ⟨B,hB⟩ := ImageRange.uniform _ (allowance m) h (pad w hw)
      exact ⟨B, fun F _ z a b ht hs _ he => hB F _ (algebraMap F (AlgebraicClosure F))
        w z a b ht (by unfold allowance; omega) (by unfold allowance; omega) he⟩
    exact ⟨0, fun _ _ _ _ _ _ _ hp => (h hp).elim⟩
  obtain ⟨B, hB⟩ := cover
  refine ⟨max B (price (degree w) m), ?_⟩
  intro F inst z a b ht hs hn
  have out : Outside (pad w hw) w (allowance m) b := by
    intro hd he
    obtain ⟨v,hv,e,hk⟩ := hB F z a b ht hs hd he
    exact hn ⟨v,hv,e,hk.trans (le_max_left ..)⟩
  have surv := screen rfl hw ht hs (by
    intro hf
    obtain ⟨v,hv,e,hk⟩ := extend_fill hf
    exact hn ⟨v,hv,e,hk.trans (le_max_right ..)⟩)
  exact ⟨window rfl hw ht hs surv out, surv, out⟩

theorem log_outside (w : ℕ) (hw : 0 < w) (m : ℕ) (hm : ¬ Window m (w+1)) :
    Logarithmic (pad w hw) w m := by
  obtain ⟨B, hB⟩ := finite_screen w m hw
  obtain ⟨Q, hQ⟩ := Threshold.eventual (degree w) B (by unfold degree; omega)
  refine ⟨Q, fun F _ _ hsize z a b ht hs => ?_⟩
  have hf : Filled (degree w) B (push (inc F (degree w)) z) :=
    Classical.byContradiction fun hn => hm (hB F z a b ht hs hn).1
  obtain ⟨v, hv, e, hc⟩ := hf
  exact ⟨v, hv, e, (Nat.cast_le.mpr hc).trans (hQ _ hsize)⟩

theorem log_twenty_one (w : ℕ) (hw : 0 < w) (m : ℕ) (hm : m ≤ 21) :
    Logarithmic (pad w hw) w m :=
  log_outside w hw m (by unfold Window; omega)

/-- The requested configuration already fills before extension or stabilization. -/
theorem four_thirteen_one {j : 4 ≤ wedgeRank 4} {x : Chain (SquareGL F 4)}
    {y : Chain (SquareGL F 4 × SquareGL F 4)} {v : Chain (SquareGL F (wedgeRank 4))}
    (h : Test j 1 x y v) (hx : x.support.card ≤ 4) (_hy : y.support.card ≤ 13)
    (hv : v.support.card ≤ 1) : Filled 4 8 x := by
  obtain ⟨u,hu,e,k⟩ := Orbit.single (by decide) (by decide) (Scalar.pad_injective F j)
    (show 2 ≤ ((4 : ℤ) - 2^1).natAbs by decide) h.2.2.1 h.2.2.2.2.2 hv
  exact ⟨u,hu,e,by omega⟩

abbrev Data (m w : ℕ) (hw : 0 < w) (F : Type) [Field F] :=
  Generator m (degree w) ((wedge (degree w)).gl F) (SquareGL.pad F (pad w hw))
    ((degree w : ℤ) - 2^w)

/-- Finite fields. The bound B is independent of the field and the
coefficient vector. Only the displayed integral circuits are tested. -/
def Remaining : Prop :=
  ∀ (m w : ℕ) (hw : 0 < w), Window m (w+1) →
    ∃ B, ∀ (F : Type) [Field F] [Finite F] z a b,
      Data m w hw F (z,a,b) → Survives w z a b →
      Outside (pad w hw) w (allowance m) b → ¬ Restricted (degree w) m m z → ¬ Cosets m z →
      Filled (degree w) B (push (inc F (degree w)) z)

private theorem larger {G : Type} [Group G] {z : Chain G} {B C : ℕ}
    (h : Filled d B z) (e : B ≤ C) : Filled d C z := by
  obtain ⟨v, hv, he, hs⟩ := h
  exact ⟨v, hv, he, hs.trans e⟩

theorem support_iff : AllSupport ↔ Remaining := by
  constructor
  · intro h m w hw _
    obtain ⟨B, hB⟩ := h w hw m
    exact ⟨B, fun F _ _ z a b hx _ _ _ _ => hB F z a b hx.1 hx.2.1⟩
  intro h w hw m
  have hd : 2 ≤ degree w := by unfold degree; omega
  obtain ⟨D, hD⟩ := finite_screen w m hw
  by_cases hwnd : Window m (w+1)
  · obtain ⟨B, hB⟩ := h m w hw hwnd
    obtain ⟨C, hC⟩ := restricted_bound (degree w) m m hd
    let k := max (max B C) (max D (Progression.bound (degree w) (m*m) m))
    refine ⟨m*k, fun F _ _ z a b ht hs => circuit_bound _ _ _ _ ?_ ht hs⟩
    intro x y v hx sx mx cx
    have hz : x ∈ Cycle _ (degree w) := ⟨hx.1, hx.2.2.2.1⟩
    have sm : x.support.card ≤ m := by omega
    by_cases hp : Filled (degree w) D (push (inc F (degree w)) x)
    · exact larger hp (le_max_of_le_right (le_max_left ..))
    by_cases hr : Restricted (degree w) m m x
    · exact larger (extend_fill (hC _ x hz sm hr)) (le_max_of_le_left (le_max_right ..))
    by_cases hc : Cosets m x
    · obtain ⟨U, fU, hU, t, hn, ht'⟩ := hc
      exact larger (extend_fill (Coset.fill_progression U hd hU hz sm hn ht'))
        (le_max_of_le_right (le_max_right ..))
    obtain ⟨_, surv, ho⟩ := hD F x y v hx sx hp
    exact larger (hB F x y v ⟨hx, sx, mx, cx⟩ surv ho hr hc)
      (le_max_of_le_left (le_max_left ..))
  · refine ⟨D, fun F _ _ z a b ht hs => ?_⟩
    exact Classical.byContradiction fun hn => hwnd (hD F z a b ht hs hn).1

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
      FreshCircuits.Clean (degree w) ((wedge (degree w)).gl (AlgebraicClosure k)) z a b →
      CosetColors.Separated ((wedge (degree w)).gl (AlgebraicClosure k))
        (SquareGL.pad _ (pad w hw)) z →
      (w ≠ 3 → 3 ≤ b.support.card) →
      Harmonic.bound (w+1) 0 ≤ a.support.card →
      (∀ M, ¬ Relay.Test M ((wedge (degree w)).gl (AlgebraicClosure k))
        (SquareGL.pad _ (pad w hw)) ((degree w : ℤ) - 2^w) z b) →
      (∀ M, Outside (pad w hw) w M b) →
      (∀ M, ¬ Restricted (degree w) M M z) → (∀ M, ¬ Cosets M z) →
      z ∈ Boundary _ (degree w)

private theorem boundary {G : Type} [Group G] {x : Chain G} {B : ℕ} (h : Filled d B x) :
    x ∈ Boundary G d := by
  obtain ⟨v, hv, e, _⟩ := h
  exact ⟨v, hv, e⟩

private theorem generator_boundary (h : ClosedRemaining) (hw : 0 < w)
    (k : Type) [Field k] (hk : Bounded.Generated k) {x}
    (hx : Data m w hw (AlgebraicClosure k) x)
    (hclean : FreshCircuits.Clean (degree w) ((wedge (degree w)).gl (AlgebraicClosure k))
      x.1 x.2.1 x.2.2)
    (hsep : CosetColors.Separated ((wedge (degree w)).gl (AlgebraicClosure k))
      (SquareGL.pad _ (pad w hw)) x.1) : x.1 ∈ Boundary _ (degree w) := by
  obtain ⟨z, a, b⟩ := x
  change z ∈ Boundary _ (degree w)
  have hc : z ∈ Cycle _ (degree w) := ⟨hx.1.1, hx.1.2.2.2.1⟩
  have sm : z.support.card ≤ m := le_trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hx.2.1
  have hd : 2 ≤ degree w := by unfold degree; omega
  by_contra hn
  have surv := screen rfl hw hx.1 hx.2.1 (fun hf => hn (boundary hf))
  have out (M : ℕ) : Outside (pad w hw) w M b := by
    intro hdeg hsplit
    obtain ⟨B,hB⟩ := ImageRange.closed _ (max m M) hdeg (pad w hw)
    have sa : a.support.card ≤ m := by
      have hh : z.support.card + a.support.card + b.support.card ≤ m := hx.2.1
      omega
    exact hn (boundary (hB _ w z a b hx.1 (sm.trans (le_max_left ..))
      (sa.trans (le_max_left ..)) (ImageRange.mono hsplit (le_max_right ..))))
  have hwnd := window rfl hw hx.1 hx.2.1 surv (out _)
  refine hn (h m w hw hwnd k hk z a b hx surv hclean hsep ?_ ?_ ?_ out ?_ ?_)
  · intro hw3
    by_contra! hsmall
    have hs := (surv.2.2.2.2.2.2.2.2.2.2.2.2.1 hw3).2 (pad w hw)
    have hJ := Scalar.pad_injective (AlgebraicClosure k) (pad w hw)
    have hv (s) (ht : s ∈ z.support) :
        degree w < (entries (s.map (SquareGL.pad (AlgebraicClosure k) (pad w hw)))).card := by
      rw [Diagonal.entries_map, Finset.card_image_of_injective _ hJ]
      have h' := hclean.1 s ht
      rw [Diagonal.entries_map] at h'
      exact h'.trans_le Finset.card_image_le
    have he := SubgroupLayers.above (k := 2) ⟨le_rfl, hsep⟩ hv hx.1.2.2.2.2.2
      (by decide) (by omega) (by
        intro s ht
        have hhi := hclean.2.2 s ht
        have hpur := hs.2.2 (show b.support.card ≤ 2 by omega) s ht
        exact ⟨_, Finset.Subset.refl _, by omega, fun x hx y hy =>
          Subgroup.mul_mem _ (hpur x hx) (Subgroup.inv_mem _ (hpur y hy))⟩)
    obtain ⟨fin,hk'⟩ := WedgeKernel.small (AlgebraicClosure k) (degree w) (by unfold degree; omega)
    obtain ⟨y,hy,ey,_⟩ := KernelPrism.fill _ 2 hk' hc he
    exact hn ⟨y,hy,ey⟩
  · by_contra! hsmall
    obtain ⟨v,hv,ev,_⟩ := Harmonic.clean (q := w+1) (by omega) hc hx.1.2.1
      hx.1.2.2.2.2.1 hclean.2.1 hsmall
    exact hn ⟨v,hv,ev⟩
  · intro M hr
    exact hn (boundary (Relay.fill hx.1.2.2.1 hx.1.2.2.2.2.2 hr))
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
  · intro h m w hw _ k inst hk z a b hx _ _ _ _ _ _ _ _ _
    exact Equivalence.closed_of_uniform (h w hw) _ z a b hx.1
  intro h w hw
  apply (Equivalence.uniform_iff_closed _ _).mpr
  apply Restriction.generated
  intro k inst hk z a b ht
  obtain ⟨x,y,t,hx,hclean,hsep,eb⟩ :=
    CosetColors.reduce_wedge _ (pad w hw) (by unfold degree; omega) ht
  obtain ⟨T, g, f, _, hg, he⟩ := decompose_inside hx le_rfl
  have eq := congrArg Prod.fst he
  simp only [Prod.fst_sum, Prod.smul_fst] at eq
  rw [← sub_add_cancel z x]
  refine (Boundary ..).add_mem eb ?_
  rw [eq]
  refine (Boundary ..).sum_mem fun i hi => (Boundary ..).smul_mem _ ?_
  obtain ⟨hg', hz, ha, hb⟩ := hg i hi
  exact generator_boundary h hw k hk hg' (FreshCircuits.mono hclean hz ha hb)
    (fun s hs => hsep s (hz hs))

theorem logarithmic_of_closed (h : ClosedRemaining) : AllWeights :=
  logarithmic (support_iff.mp (closed_iff.mpr h))

#print axioms screen
#print axioms window
#print axioms finite_screen
#print axioms log_outside
#print axioms log_twenty_one
#print axioms four_thirteen_one
#print axioms support_iff
#print axioms shared_iff
#print axioms logarithmic
#print axioms closed_iff
#print axioms logarithmic_of_closed

end WeightProof.Survivors
