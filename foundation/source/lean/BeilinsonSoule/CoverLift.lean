module

public import BeilinsonSoule.CoverCones

/-!
Arbitrary lifts on different orders of a triple need not be alternating.
Use one linear section per actual intersection subspace, a construction
that works even when distinct index sets yield the same subspace.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Cover

variable {I V W : Type*}
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

theorem sections (f : V →ₗ[ℚ] W) :
    ∃ s : Submodule ℚ V → W →ₗ[ℚ] V, (∀ A w, s A w ∈ A) ∧
      ∀ A v, v ∈ A → f (s A (f v)) = f v := by
  choose t ht using fun A : Submodule ℚ V => Overlap.section_on_range (f.comp A.subtype)
  refine ⟨fun A => A.subtype.comp (t A),fun A w => (t A w).property,?_⟩
  intro A v hv
  exact ht A ⟨v,hv⟩

variable {A : Rows I V} {B : Rows I W}

theorem Pairs.lift {b : I → I → W} (h : Pairs B b) (A : Rows I V) (f : V →ₗ[ℚ] W)
    (has : ∀ i j, ∃ v, v ∈ A i ⊓ A j ∧ f v = b i j) :
    ∃ a, Pairs A a ∧ ∀ i j, f (a i j) = b i j := by
  obtain ⟨s,hs,ls⟩ := sections f
  refine ⟨fun i j => s (A i ⊓ A j) (b i j),⟨fun i j => hs _ _,?_⟩,?_⟩
  · intro i j
    rw [inf_comm (A j) (A i),h.skew i j,map_neg]
  · intro i j
    obtain ⟨v,hv,hf⟩ := has i j
    dsimp only
    rw [← hf]
    exact ls _ _ hv

theorem Triples.lift {b : I → I → I → W} (h : Triples B b) (A : Rows I V)
    (f : V →ₗ[ℚ] W)
    (has : ∀ i j k, ∃ v, v ∈ A i ⊓ A j ⊓ A k ∧ f v = b i j k) :
    ∃ a, Triples A a ∧ ∀ i j k, f (a i j k) = b i j k := by
  obtain ⟨s,hs,ls⟩ := sections f
  refine ⟨fun i j k => s (A i ⊓ A j ⊓ A k) (b i j k),⟨fun i j k => hs _ _,?_,?_⟩,?_⟩
  · intro i j k
    rw [inf_comm (A j) (A i),h.skew i j k,map_neg]
  · intro i j k
    rw [inf_comm (A j ⊓ A k) (A i),← inf_assoc,h.rotate i j k]
  · intro i j k
    obtain ⟨v,hv,hf⟩ := has i j k
    dsimp only
    rw [← hf]
    exact ls _ _ hv

theorem Pairs.image {b : I → I → V} (h : Pairs A b)
    (f : V →ₗ[ℚ] W) (mem : ∀ i v, v ∈ A i → f v ∈ B i) :
    Pairs B (fun i j => f (b i j)) :=
  ⟨fun i j => ⟨mem _ _ (h.onPair i j).1,mem _ _ (h.onPair i j).2⟩,
    fun i j => by rw [h.skew i j,map_neg]⟩

theorem Triples.image {c : I → I → I → V} (h : Triples A c)
    (f : V →ₗ[ℚ] W) (mem : ∀ i v, v ∈ A i → f v ∈ B i) :
    Triples B (fun i j k => f (c i j k)) :=
  ⟨fun i j k => ⟨⟨mem _ _ (h.onTriple i j k).1.1,mem _ _ (h.onTriple i j k).1.2⟩,
    mem _ _ (h.onTriple i j k).2⟩, fun i j k => by rw [h.skew i j k,map_neg],
    fun i j k => by rw [h.rotate i j k]⟩

theorem Pairs.sub {b c : I → I → V} (h : Pairs A b) (k : Pairs A c) :
    Pairs A (fun i j => b i j - c i j) :=
  ⟨fun i j => Submodule.sub_mem _ (h.onPair i j) (k.onPair i j),
    fun i j => by rw [h.skew i j,k.skew i j]; abel⟩

end BeilinsonSoule.Cover
