import TwinPair
import TwinTransfer

/-!
A comparison between two copies descends to an actual representative over the ground field. Neither the support of the input nor the support of the filling increases.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Twin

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

def Relative (T : Test r n) (d k : ℕ) (x : Chain (special (Star F) r)) : Prop :=
  ∃ y ∈ Cycle (special F r) d, y.support.card ≤ x.support.card ∧
    Filled d k (T.out _ x - push (SquareGL.map (std F) n) (T.out F y))

theorem separate {x : Chain (special (Star F) r)} (hx : x ∈ Cycle _ d)
    (h : Filled d k (diff (T.out _ x))) : Relative T d k x := by
  obtain ⟨X,hX,eX,cX⟩ := lift_small _ (onto (seq F) r) hx.1
  let b := T.out (ℕ → F) X
  have he : push (QuotientMap (seq F) n) b = T.out _ x := by
    unfold b
    rw [QuotientMap,T.commute]
    exact congrArg (T.out _) eX
  rw [← limit_both _ b he] at h
  obtain ⟨i,hi,hf⟩ := ((cycles (seq F) d r X.support).and (transfer _ _ h)).exists
  have hc := (hi _ ((Finsupp.mem_supported _ _).mpr (Set.Subset.refl _)) hX).mp (eX.symm ▸ hx)
  refine ⟨_,hc,(push_cost _ _).trans cX,?_⟩
  rw [eval_both] at hf
  unfold b at hf
  rw [Ev,T.commute] at hf
  exact hf

theorem doubles {x : Chain (special (Star F) r)}
    (h : Relative T d k x) : Filled d (k+k) (diff (T.out _ x)) := by
  obtain ⟨y,_,_,v,hv,he,hk⟩ := h
  refine ⟨diff v,(Graded _ _).sub_mem (push_graded _ hv) (push_graded _ hv),?_,?_⟩
  · rw [diff,map_sub, bd_push, bd_push, he, map_sub, map_sub, sub_sub_sub_comm]
    exact (congrArg (fun u => diff (T.out _ x) - u) (from_base (T.out _ y))).trans (sub_zero _)
  exact (Finset.card_le_card Finsupp.support_sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((push_cost _ _).trans hk) ((push_cost _ _).trans hk)))

#print axioms separate
#print axioms doubles

end WeightProof.Twin
