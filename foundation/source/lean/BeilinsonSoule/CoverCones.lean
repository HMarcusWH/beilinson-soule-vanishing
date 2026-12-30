module

public import BeilinsonSoule.PatchAverage

/-!
Two explicit contractions for Čech chains of subspaces. A family
may share a basis of the ambient space. Assign each basis element
to one of the spaces containing it. In degree zero the contraction
is antisymmetrized, in degree one it is a cyclic sum.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Cover

open Finset

variable {I V W : Type*} [Fintype I]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

abbrev Rows (I V : Type*) [AddCommGroup V] [Module ℚ V] := I → Submodule ℚ V

structure Partition (A : Rows I V) where
  p : I → V →ₗ[ℚ] V
  lands : ∀ i v, p i v ∈ A i
  keeps : ∀ i j v, v ∈ A j → p i v ∈ A j
  total : ∀ i v, v ∈ A i → ∑ j, p j v = v

structure Pairs (A : Rows I V) (b : I → I → V) : Prop where
  onPair : ∀ i j, b i j ∈ A i ⊓ A j
  skew : ∀ i j, b j i = -b i j

structure Triples (A : Rows I V) (c : I → I → I → V) : Prop where
  onTriple : ∀ i j k, c i j k ∈ A i ⊓ A j ⊓ A k
  skew : ∀ i j k, c j i k = -c i j k
  rotate : ∀ i j k, c j k i = c i j k

def Cycle (A : Rows I V) (b : I → I → V) :=
  Pairs A b ∧ ∀ i, ∑ j, b i j = 0

def Filled (A : Rows I V) (b : I → I → V) :=
  ∃ c, Triples A c ∧ ∀ i j, ∑ k, c i j k = b i j

variable {A : Rows I V}

theorem Pairs.sum_zero {b : I → I → V} (h : Pairs A b) : ∑ i, ∑ j, b i j = 0 := by
  have g : (∑ i, ∑ j, b i j) = -(∑ i, ∑ j, b i j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    exact h.skew i j
  have m : (2:ℚ) • (∑ i, ∑ j, b i j) = 0 := by
    rw [two_smul,add_eq_zero_iff_eq_neg]
    exact g
  exact (smul_eq_zero.mp m).resolve_left (by norm_num)

theorem Triples.cycle {c : I → I → I → V} (h : Triples A c) :
    Cycle A (fun i j => ∑ k, c i j k) := by
  refine ⟨⟨fun i j => Submodule.sum_mem _ (fun k _ => (h.onTriple i j k).1),?_⟩,?_⟩
  · intro i j
    simp only [h.skew i j,sum_neg_distrib]
  · intro i
    have q : Pairs A (c i) := by
      refine ⟨fun j k => ⟨(h.onTriple i j k).1.2,(h.onTriple i j k).2⟩,?_⟩
      intro j k
      rw [← h.rotate i k j,h.skew j k i,h.rotate i j k]
    exact q.sum_zero

theorem Partition.vertices (part : Partition A) (v : I → V)
    (hw : ∀ i, v i ∈ A i) (h : ∑ i, v i = 0) :
    ∃ b, Pairs A b ∧ ∀ i, ∑ j, b i j = v i := by
  refine ⟨fun i j => part.p j (v i) - part.p i (v j),⟨?_,?_⟩,?_⟩
  · intro i j
    exact Submodule.sub_mem _
      ⟨part.keeps _ _ _ (hw i),part.lands _ _⟩ ⟨part.lands _ _,part.keeps _ _ _ (hw j)⟩
  · intro i j
    rw [neg_sub]
  · intro i
    rw [sum_sub_distrib,part.total i (v i) (hw i),← map_sum,h,map_zero,sub_zero]

theorem Partition.edges (part : Partition A) {b : I → I → V} (h : Cycle A b) :
    Filled A b := by
  have tr (i j k : I) := part.keeps k i _ (h.1.onPair i j).1
  have ts (i j k : I) := part.keeps k j _ (h.1.onPair i j).2
  refine ⟨fun i j k => part.p k (b i j) + part.p i (b j k) + part.p j (b k i),⟨?_,?_,?_⟩,?_⟩
  · intro i j k
    exact Submodule.add_mem _ (Submodule.add_mem _
      ⟨⟨tr i j k,ts i j k⟩,part.lands _ _⟩
      ⟨⟨part.lands _ _,tr j k i⟩,ts j k i⟩)
        ⟨⟨ts k i j,part.lands _ _⟩,tr k i j⟩
  · intro i j k
    rw [h.1.skew i j,h.1.skew k i,h.1.skew j k,map_neg,map_neg,map_neg]
    abel
  · intro i j k
    abel
  · intro i j
    have rev : ∑ k, b k i = 0 := by
      simp only [h.1.skew i,sum_neg_distrib,h.2,neg_zero]
    rw [sum_add_distrib,sum_add_distrib,part.total i _ (h.1.onPair i j).1,
      ← map_sum,← map_sum,h.2,rev,map_zero,map_zero,add_zero,add_zero]

end BeilinsonSoule.Cover
