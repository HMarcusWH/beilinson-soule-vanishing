module

public import BeilinsonSoule.CoverComparison

/-!
Comparison through a system of local projections on subspaces.
Two projections only have to agree on their common domain.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Cover

open Finset

variable {I V U : Type*} [Fintype I] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] [Module ℚ U]
  {A : Rows I V} {B : Rows I U}

structure LocalMap (A : Rows I V) (B : Rows I U) where
  proj : I → V →ₗ[ℚ] U
  into : ∀ i v, v ∈ A i → proj i v ∈ B i
  pair : ∀ i j v, v ∈ A i ⊓ A j → proj i v = proj j v

namespace LocalMap

variable (f : LocalMap A B)

def send (z : I → I → V) (i j : I) := f.proj i (z i j)

omit [Fintype I] in
theorem pairs {z : I → I → V} (h : Pairs A z) : Pairs B (f.send z) := by
  constructor
  · intro i j
    have m := h.onPair i j
    refine ⟨f.into i _ m.1,?_⟩
    unfold send
    rw [f.pair i j _ m]
    exact f.into j _ m.2
  · intro i j
    unfold send
    rw [h.skew i j, map_neg, f.pair i j _ (h.onPair i j)]

theorem cycle {z : I → I → V} (h : Cycle A z) : Cycle B (f.send z) := by
  refine ⟨f.pairs h.1,?_⟩
  intro i
  unfold send
  rw [← map_sum, h.2, map_zero]

omit [Fintype I] in
theorem triples {c : I → I → I → V} (h : Triples A c) :
    Triples B (fun i j k => f.proj i (c i j k)) := by
  constructor
  · intro i j k
    have m := h.onTriple i j k
    refine ⟨⟨f.into i _ m.1.1,?_⟩,?_⟩
    · rw [f.pair i j _ m.1]
      exact f.into j _ m.1.2
    rw [f.pair i k _ ⟨m.1.1,m.2⟩]
    exact f.into k _ m.2
  · intro i j k
    rw [h.skew i j k, map_neg, f.pair i j _ (h.onTriple i j k).1]
  · intro i j k
    rw [h.rotate i j k, f.pair i j _ (h.onTriple i j k).1]

theorem filled {z : I → I → V} (h : Filled A z) : Filled B (f.send z) := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨_,f.triples hc,?_⟩
  intro i j
  unfold send
  rw [← map_sum, he i j]

/-- Reflection of boundaries for arrays by a compatible local retraction. -/
theorem reflect (g : LocalMap B A)
    (ret : ∀ i x, x ∈ A i → g.proj i (f.proj i x) = x)
    {z : I → I → V} (h : Pairs A z) :
    Filled B (f.send z) ↔ Filled A z := by
  refine ⟨fun hz => ?_,f.filled⟩
  have he : g.send (f.send z) = z := by
    funext i j
    exact ret i _ (h.onPair i j).1
  rw [← he]
  exact g.filled hz

end LocalMap

variable {W X Y : Type*} [AddCommGroup W] [Module ℚ W]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

/-- The projective comparison at length five, for a given finite family.
The hypotheses separate the local exactness from the analytic retraction. -/
theorem Data.retracted (D : Data I W X Y V) (f : LocalMap D.space B) (g : LocalMap B D.space)
    (ret : ∀ i x, x ∈ D.space i → g.proj i (f.proj i x) = x)
    {a : I → X} {b : I → I → Y} (h : D.Relates a b) :
    D.Bounds a ↔ Filled B (f.send (fun i j => D.value (b i j))) := by
  rw [D.single h, f.reflect g ret (h.2.1.image D.value D.mem4)]

end BeilinsonSoule.Cover
