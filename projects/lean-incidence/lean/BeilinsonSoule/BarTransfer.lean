module

public import BeilinsonSoule.BarPairFaces

/-!
One relative simplex with finite faces for every normalized rational cycle.
Length n+1 is homological degree n. The corrected cycle in the wreath group
uses ordinary coinvariants. The final statement compares its transfer with
the given cycle in normalized coinvariants.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Bar

open Moore

variable {G X I : Type*} [Group G]

namespace Matching

def based (A : Matching X I G) (a : X) : Matching X I G where
  pos j i := (A.pos a i)⁻¹ * A.pos j i
  neg j i := (A.neg a i)⁻¹ * A.neg j i
  edge j := ⟨(A.edge j).perm,fun i =>
    (A.neg a i)⁻¹ * (A.edge j).shift i * A.pos a ((A.edge j).perm i)⟩
  pair i j ne v := by
    simp [mul_assoc, A.pair i j ne]

variable [Fintype I]

theorem based_norm (A : Matching X I G) (a : X) (w : List X) :
    norm ((A.based a).inp w) = norm (A.inp w) := by
  have e (P : X → I → G) :
      norm (lists (fun j i => (P a i)⁻¹ * P j i) (b w)) = norm (lists P (b w)) := by
    rw [lists_eq, lists_eq, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [trans, push_comp, Function.comp_def] using
      norm_trans (P a i)⁻¹ (push (fun j => P j i) (b w))
  simp only [inp, based, map_sub, e]

omit [Fintype I] in
theorem based_edge (A : Matching X I G) {a j : X} (ne : j ≠ a) (i : I) :
    ((A.based a).edge j).shift i = 1 := by
  simp [based, mul_assoc, A.pair j a ne]

end Matching

/-- The nonzero multiple and sheet count are existential. Every proper
subword lies over a finite subgroup. All letters after the first have
trivial group labels. The difference from the single simplex is a finite
chain of finite words. The comparison is witnessed by an actual boundary. -/
theorem one_relative_simplex {n : ℕ} (hn : 0 < n) {z : Chain G} (cy : Cycle (n+1) z) :
    ∃ (c l : ℕ) (y : List (Wreath (Fin l) G)) (v : Chain (Wreath (Fin l) G)),
     0 < c ∧ y.length = n+1 ∧
     (∀ a ∈ y.tail, ∀ i, a.shift i = 1) ∧
     (∀ t : List (Wreath (Fin l) G), t.Sublist y → t.length < n+1 → FiniteWord t) ∧
     Len (n+1) v ∧ coin (d v) = 0 ∧ Over FiniteWord (b y - v) ∧
     Cycle (n+1) (Wreath.transfer v) ∧
     Bounds (n+1) (Wreath.transfer v - sign (n+1) • (c : ℚ) • z) := by
  obtain ⟨a,len,eq,bal⟩ := balanced cy
  obtain ⟨c,l,A,hc,he⟩ := pair_input len bal
  have big : 2 ≤ (labels (n+1)).length := by simp; omega
  obtain ⟨y,v,k,ly,small,rfl,lv,cv,fin,ct,_,_,bnd⟩ :=
    (A.based 0).one_simplex (label_nodup (n+1)) big
  simp only [label_length] at ly small lv ct bnd
  refine ⟨c,l,_,v,hc,ly,?_,?_,lv,cv,fin,ct,?_⟩
  · intro g hg i
    simp only [labels, List.ofFn_succ, List.map_cons, List.tail_cons] at hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hj
    exact A.based_edge (Fin.succ_ne_zero _) i
  · intro t h lt
    obtain ⟨s,hs,rfl⟩ := List.sublist_map_iff.mp h
    rw [List.length_map] at lt
    exact small _ hs lt
  · obtain ⟨k',lk,hk⟩ := bnd
    refine ⟨k',lk,?_⟩
    rw [hk,map_sub,map_smul,A.based_norm,he,map_smul,eq,map_sub,map_smul,map_smul]

end BeilinsonSoule.Bar
