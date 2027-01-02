import SpreadClosed
import SpreadFamily

/-!
Two criteria for the whole stable primitive conjecture. The arithmetic assertion over the algebraic numbers is kept explicit in each.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Spread

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton


open Filter SixPoint.Elimination PatternTransfer AbelianGrowth Compact
local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {R S : Type} [CommRing R] [CommRing S]


open WeightProof.FieldTest

variable {E K : Type} [Field E] [Field K] {T : Test r n}

open WeightProof.Twin

def Ground (T : Test r n) (d : ℕ) := Solves T Qbar d

def Sparse (T : Test r n) (d : ℕ) :=
  Ground T d ∧ (∀ m, ¬ Many T (Twin.Star Qbar) d m) ∧
  ∀ p : ℕ, ∀ [Fact p.Prime], ∀ m, ¬ Many T (Twin.Star (Pbar p)) d m

theorem thin (h : Solves T F d) (m : ℕ) : ¬ Many T F d m := by
  rintro ⟨x,hx,he⟩
  exact he.ne_zero ∅ ((value_zero _).mpr (h _ (hx _).1))

theorem sparse (h : ∀ (L : Type) [Field L], Solves T L d) : Sparse T d :=
  ⟨h _,thin (h _),fun _ _ => thin (h _)⟩

theorem of_sparse (h : Sparse T d) : Check T d :=
  ⟨h.1,fun _ hx => Classical.byContradiction fun hn => h.2.1 _ (continuum hx hn),
    fun p _ _ hx => Classical.byContradiction fun hn => h.2.2 p _ (continuum hx hn)⟩

theorem uniform_rank (h : Uniform T d m) : RankBound T d m := by
  obtain ⟨k,hk⟩ := h
  refine ⟨1,k,?_⟩
  intro L inst fin u hu
  obtain ⟨v,hv,he,hc⟩ := hk L (u 0) (hu 0).1 (hu 0).2
  refine ⟨fun _ => 1,fun h => one_ne_zero (congrFun h 0),?_⟩
  simp only [Fin.sum_univ_one,one_smul]
  exact ⟨_,push_graded _ hv,(bd_push _ _).trans (congrArg _ he),(push_cost _ _).trans hc⟩

theorem of_rank (hg : Ground T d) (h : ∀ m, RankBound T d m) : Check T d := by
  have : Countable Qbar := Specialize.countable_closure _
  refine ⟨hg,exchange _ h,fun p _ => ?_⟩
  let _ : Countable (Pbar p) := Specialize.countable_closure _
  exact exchange _ h

def Require (R : ∀ {r n}, Test r n → ℕ → Prop) : Prop :=
  R square 4 ∧ ∀ w d, 2 ≤ w → 2*w ≤ d → 5 ≤ d → R (newton (d-1) d w) d

theorem sparse_iff : BeilinsonSoule ↔ Require Sparse := by
  constructor
  · intro h
    refine ⟨sparse fun F _ => square_solves (h F 2 4 (by decide) (by decide)),?_⟩
    intro w d hw hd _
    exact sparse fun F _ => newton_solves (by omega) (by omega) (h F w d (by omega) hd)
  intro h
  exact Twin.all_iff.mpr ⟨of_sparse h.1,fun w d hw hd hl => of_sparse (h.2 w d hw hd hl)⟩

theorem four_suffices (hg : Ground square 4) (h : ∀ m, RankBound square 4 m) :
    ∀ (L : Type) [Field L], Vanishes L 2 4 := Twin.four_iff.mpr (of_rank hg h)

theorem rank_iff : BeilinsonSoule ↔ Require Ground ∧ Checks RankBound := by
  constructor
  · intro h
    have hu := FieldTest.all_uniform h
    have hs := sparse_iff.mp h
    exact ⟨⟨hs.1.1,fun w d hw hd hl => (hs.2 w d hw hd hl).1⟩,
      fun m => uniform_rank (hu.1 m),fun w d hw hd hl m => uniform_rank (hu.2 w d hw hd hl m)⟩
  rintro ⟨hg,h⟩
  exact Twin.all_iff.mpr ⟨of_rank hg.1 h.1,
    fun w d hw hd hl => of_rank (hg.2 w d hw hd hl) (h.2 w d hw hd hl)⟩

#print axioms thin
#print axioms sparse
#print axioms of_sparse
#print axioms uniform_rank
#print axioms of_rank
#print axioms sparse_iff
#print axioms four_suffices
#print axioms rank_iff

end WeightProof.Spread
