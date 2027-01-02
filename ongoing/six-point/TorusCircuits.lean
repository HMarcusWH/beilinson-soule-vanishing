import TorusExclude
import LoopCircuits
import AnchorVirtual

/-!
Arbitrary-support necessary conditions on a stable counterexample.
In each test one connected component has a loop group with nonzero
stable homology image modulo all diagonal subgroup contributions. The test allows a different component each time.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget PolyRep Stable SixPoint.Elimination
open WeightProof
open scoped Classical

namespace WeightProof.TorusCircuits

open WeightProof.Torus WeightProof.Anchor SixPoint.Diagonal

open StablePencil WitnessTransfer Stages SubgroupLayers

variable {F : Type} [Field F] {w d r n m : ℕ} {u : r ≤ n} {v : wedgeRank r ≤ n}
    {z : Chain (SquareGL F r)} {a : Chain (SquareGL F r × SquareGL F r)}
    {b : Chain (SquareGL F n)}

structure Residual (F : Type) [Field F] (d : ℕ) {r n : ℕ}
    (L J : SquareGL F r →* SquareGL F n) (c : ℤ)
    (z : Chain (SquareGL F r)) (a : Chain (SquareGL F r × SquareGL F r))
    (b : Chain (SquareGL F n)) : Prop where
  previous : Anchor.Residual d L J c z a b
  diagonal : ∀ i, Sees (toral F d r) (proj _ i) (side _ i) d a
  forward : ∀ U, Separates U L J z → Sees (toral F d n) (MonoidHom.id _) U d b
  backward : ∀ U, Separates U J L z → Sees (toral F d n) (MonoidHom.id _) U d b

theorem necessary (hdeg : 2*(w+1) ≤ d) (hd : 4 ≤ d) (hr : Stages.Large w d r)
    (ht : AtRank d u v w z a b)
    (hs : Anchor.Residual d (liftWedge F v) (SquareGL.pad F u) ((r : ℤ) - 2^w) z a b)
    (hn : z ∉ stableKernel F d r) :
    Residual F d (liftWedge F v) (SquareGL.pad F u) ((r : ℤ) - 2^w) z a b := by
  have hz : z ∈ Cycle _ d := (primitive ht).1
  have ha := ht.2.1
  have hb := ht.2.2.1
  have ea := ht.2.2.2.2.1
  have eb := ht.2.2.2.2.2
  have no : z ∉ toral F d r := fun h => hn (toral_fill (by omega) (by omega) ht h)
  have nr : push (SquareGL.pad F u) z ∉ toral F d n := fun h => no (toral_reflect h)
  have hc : ((r : ℤ) - 2^w : ℤ) ≠ 0 := by
    have hh : (2 : ℤ)^w + 2 ≤ (r : ℤ) := by exact_mod_cast hr.2.2
    omega
  have hc' : (((r : ℤ) - 2^w : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hc
  refine ⟨hs,diagonal_detect (by omega) hz ha ea boundary_toral no,?_,?_⟩
  · intro U hu
    exact exterior_detect (p := 1) (by omega) hc' hz hb (by rw [one_smul];exact eb)
      hu boundary_toral nr
  intro U hu
  have nl : push (liftWedge F v) z ∉ toral F d n := by
    intro hl
    have hh := (toral F d n).sub_mem hl (boundary_toral (show bd b ∈ Boundary _ d from ⟨b,hb,rfl⟩))
    rw [eb,sub_sub_cancel] at hh
    exact nr (((toral F d n).smul_mem_iff hc').mp hh)
  refine exterior_detect (p := -(((r : ℤ) - 2^w : ℤ) : ℚ)) (q := -1) (by omega)
    (by decide) hz hb ?_ hu boundary_toral nl
  rw [eb,neg_smul,neg_one_smul,sub_neg_eq_add,add_comm,sub_eq_add_neg]

def Remaining : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d r, 0 < w → 2*(w+1) ≤ d → Stages.Large w d r →
    ∀ (n : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) m z a b,
      FullCircuits.Data d u v w m (AlgebraicClosure k) (z,a,b) →
      Residual _ d (liftWedge _ v) (SquareGL.pad _ u) ((r : ℤ) - 2^w) z a b →
      ∃ (s : ℕ) (p : r ≤ s), push (SquareGL.pad _ p) z ∈ Boundary _ d

theorem all_iff : BeilinsonSoule ↔ Remaining := by
  rw [Anchor.all_iff]
  constructor
  · intro h k inst hk w d r hw hd hr n u v m z a b hg hs
    exact h k hk w d r hw hd hr n u v m z a b hg hs.previous
  intro h k inst hk w d r hw hd hr n u v m z a b hg hs
  rw [← kernel_iff (primitive hg.1)]
  by_contra hn
  have hs' := necessary hd (by omega) hr hg.1 hs hn
  exact hn ((kernel_iff (primitive hg.1)).mpr (h k hk w d r hw hd hr n u v m z a b hg hs'))

#print axioms necessary
#print axioms all_iff

end WeightProof.TorusCircuits
