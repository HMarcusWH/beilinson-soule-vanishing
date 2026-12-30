module

public import BeilinsonSoule.CoverComparison

/-!
For regular rational patches of dimension at most three, a nonzero
logarithmic two-form on a triple forces equality of the pair and triple
coefficient spaces. Only this implication is used here.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Cover

open Finset

variable {I V W : Type*} [Fintype I] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

def restricted (A : Rows I V) (f : V →ₗ[ℚ] W) : Rows I V :=
  fun i => A i ⊓ LinearMap.ker f

def Saturated (A : Rows I V) (f : V →ₗ[ℚ] W) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → k ≠ i → ∀ v ∈ A i ⊓ A j ⊓ A k, f v ≠ 0 →
    A i ⊓ A j ⊓ A k = A i ⊓ A j

variable {A : Rows I V} {f : V →ₗ[ℚ] W}

omit [Fintype I] in
theorem Triples.equal_zero {c : I → I → I → V} (h : Triples A c) (i j : I) :
    c i i j = 0 := by
  have e : (2 : ℚ) • c i i j = 0 := by
    rw [two_smul,add_eq_zero_iff_eq_neg]
    exact h.skew i i j
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

omit [Fintype I] in
theorem Saturated.pair {c : I → I → I → V} (h : Saturated A f)
    (t : Triples A c) (i j k : I) (hn : f (c i j k) ≠ 0) :
    A i ⊓ A j ⊓ A k = A i ⊓ A j := by
  have nz : c i j k ≠ 0 := fun e => hn (by rw [e,map_zero])
  refine h i j k ?_ ?_ ?_ _ (t.onTriple i j k) hn
  · intro e; subst j; exact nz (t.equal_zero i k)
  · intro e; subst k
    exact nz ((t.rotate i j j).symm.trans (t.equal_zero j i))
  · intro e; subst k
    exact nz ((t.rotate i i j).trans (t.equal_zero i j))

/-- The correction acts on each triple separately. Zero entries stay zero. -/
theorem Saturated.correct (h : Saturated A f) {c : I → I → I → V}
    (t : Triples A c) (kill : ∀ i j, f (∑ k, c i j k) = 0) :
    ∃ d, Triples (restricted A f) d ∧
      (∀ i j k, c i j k = 0 → d i j k = 0) ∧
      (∀ i j, ∑ k, d i j k = ∑ k, c i j k) := by
  obtain ⟨s,mem,section_on⟩ := sections f
  let d (i j k : I) := c i j k - s (A i ⊓ A j ⊓ A k) (f (c i j k))
  refine ⟨d,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i j k
    have m : d i j k ∈ A i ⊓ A j ⊓ A k :=
      Submodule.sub_mem _ (t.onTriple i j k) (mem _ _)
    have z : d i j k ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker]
      unfold d
      rw [map_sub,section_on _ _ (t.onTriple i j k),sub_self]
    exact ⟨⟨⟨m.1.1,z⟩,⟨m.1.2,z⟩⟩,⟨m.2,z⟩⟩
  · intro i j k
    unfold d
    rw [inf_comm (A j) (A i), t.skew i j k, map_neg, map_neg]
    abel
  · intro i j k
    unfold d
    rw [inf_comm (A j ⊓ A k) (A i), ← inf_assoc, t.rotate i j k]
  · intro i j k hz
    unfold d
    rw [hz,map_zero,map_zero,sub_zero]
  · intro i j
    have e (k : I) : d i j k = c i j k - s (A i ⊓ A j) (f (c i j k)) := by
      unfold d
      by_cases hz : f (c i j k) = 0
      · rw [hz,map_zero,map_zero]
      · rw [h.pair t i j k hz]
    simp only [e,sum_sub_distrib,← map_sum,kill,map_zero,sub_zero]

theorem Saturated.reflect (h : Saturated A f) {b : I → I → V}
    (hb : Pairs (restricted A f) b) :
    Filled (restricted A f) b ↔ Filled A b := by
  constructor
  · rintro ⟨c,t,e⟩
    exact ⟨c,⟨fun i j k =>
      ⟨⟨(t.onTriple i j k).1.1.1,(t.onTriple i j k).1.2.1⟩,(t.onTriple i j k).2.1⟩,
      t.skew,t.rotate⟩,e⟩
  · rintro ⟨c,t,e⟩
    have kill (i j : I) : f (∑ k, c i j k) = 0 := by
      rw [e]
      exact (hb.onPair i j).1.2
    obtain ⟨d,hd,_,q⟩ := h.correct t kill
    exact ⟨d,hd,fun i j => (q i j).trans (e i j)⟩

omit [Fintype I] in
theorem Saturated.shrink (h : Saturated A f) (D : Submodule ℚ V) :
    Saturated (fun i => A i ⊓ D) f := by
  intro i j k hij hjk hki v hv hn
  have e := h i j k hij hjk hki v ⟨⟨hv.1.1.1,hv.1.2.1⟩,hv.2.1⟩ hn
  apply le_antisymm inf_le_left
  intro x hx
  have m : x ∈ A i ⊓ A j ⊓ A k := by rw [e]; exact ⟨hx.1.1,hx.2.1⟩
  exact ⟨hx,⟨m.2,hx.1.2⟩⟩

theorem Saturated.project (h : Saturated A f) (D : Submodule ℚ V)
    (r : V →ₗ[ℚ] V) (keep : ∀ i x, x ∈ A i → r x ∈ A i ⊓ D)
    {b : I → I → V} (fix : ∀ i j, r (b i j) = b i j)
    (kill : ∀ i j, f (b i j) = 0) (e : Filled A b) :
    Filled (restricted (fun i => A i ⊓ D) f) b := by
  obtain ⟨c,t,g⟩ := e
  have t' := t.image (B := fun i => A i ⊓ D) r keep
  have e' (i j : I) : ∑ k, r (c i j k) = b i j := by rw [← map_sum,g,fix]
  obtain ⟨d,hd,_,q⟩ := (h.shrink D).correct t' (by intro i j; rw [e',kill])
  exact ⟨d,hd,fun i j => (q i j).trans (e' i j)⟩

end BeilinsonSoule.Cover
