import TorusCircuits
import PolarTest

/-!
A weight-sensitive version of the circuit test. One can first remove
any linear subspace missing the original direction. The detector
then survives in at least one component for each separation.

Induction on the weight permits the no-product hypothesis.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget PolyRep Stable SixPoint.Elimination
open WeightProof
open scoped Classical

namespace WeightProof.PolarCircuits

open WeightProof.Torus WeightProof.Anchor WeightProof.Polar SixPoint.Diagonal

open StablePencil WitnessTransfer Stages SubgroupLayers

variable {F : Type} [Field F] {w d r n m : ℕ} {u : r ≤ n} {v : wedgeRank r ≤ n}
    {z : Chain (SquareGL F r)} {a : Chain (SquareGL F r × SquareGL F r)}
    {b : Chain (SquareGL F n)}

structure Visible {q : ℕ} (S : Submodule ℚ (Weight F d q))
    (L J : SquareGL F r →* SquareGL F n)
    (z : Chain (SquareGL F r)) (a : Chain (SquareGL F r × SquareGL F r))
    (b : Chain (SquareGL F n)) : Prop where
  diagonal : ∀ i, Sees (testSpace S r) (proj _ i) (side _ i) d a
  forward : ∀ U, Separates U L J z → Sees (testSpace S n) (MonoidHom.id _) U d b
  backward : ∀ U, Separates U J L z → Sees (testSpace S n) (MonoidHom.id _) U d b

theorem visible (hr : Stages.Large w d r) (hd : 4 ≤ d)
    (ht : AtRank d u v w z a b)
    {S : Submodule ℚ (Weight F d (w+1))}
    (no : z ∉ testSpace S r) :
    Visible S (liftWedge F v) (SquareGL.pad F u) z a b := by
  have hz : z ∈ Cycle _ d := (primitive ht).1
  have ha := ht.2.1
  have hb := ht.2.2.1
  have ea := ht.2.2.2.2.1
  have eb := ht.2.2.2.2.2
  have nr : push (SquareGL.pad F u) z ∉ testSpace S n :=
    fun h => no ((test_pad u hz).mp h)
  have hc : ((r : ℤ) - 2^w : ℤ) ≠ 0 := by
    have hh : (2 : ℤ)^w + 2 ≤ (r : ℤ) := by exact_mod_cast hr.2.2
    omega
  have hc' : (((r : ℤ) - 2^w : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hc
  refine ⟨diagonal_detect (by omega) hz ha ea (test_boundary S _) no,?_,?_⟩
  · intro U hu
    exact exterior_detect (p := 1) (by omega) hc' hz hb (by rw [one_smul];exact eb)
      hu (test_boundary S _) nr
  intro U hu
  have nl : push (liftWedge F v) z ∉ testSpace S n := by
    intro hl
    have hh := (testSpace S n).sub_mem hl ((test_boundary S _) (show bd b ∈ Boundary _ d from ⟨b,hb,rfl⟩))
    rw [eb,sub_sub_cancel] at hh
    exact nr (((testSpace S n).smul_mem_iff hc').mp hh)
  refine exterior_detect (p := -(((r : ℤ) - 2^w : ℤ) : ℚ)) (q := -1) (by omega)
    (by decide) hz hb ?_ hu (test_boundary S _) nl
  rw [eb,neg_smul,neg_one_smul,sub_neg_eq_add,add_comm,sub_eq_add_neg]

structure Residual (F : Type) [Field F] (d q : ℕ) {r n : ℕ}
    (L J : SquareGL F r →* SquareGL F n) (c : ℤ)
    (z : Chain (SquareGL F r)) (a : Chain (SquareGL F r × SquareGL F r))
    (b : Chain (SquareGL F n)) : Prop where
  previous : TorusCircuits.Residual F d L J c z a b
  first : Earlier F q
  nosplit : NoSplit F d q
  seen : Visible (⊥ : Submodule ℚ (Weight F d q)) L J z a b
  directional : ∀ S : Submodule ℚ (Weight F d q), z ∉ testSpace S r → Visible S L J z a b

theorem necessary (hdeg : 2*(w+1) ≤ d) (hd : 4 ≤ d) (hr : Stages.Large w d r)
    (ht : AtRank d u v w z a b) (he : Earlier F (w+1))
    (hs : FullCircuits.Residual d (liftWedge F v) (SquareGL.pad F u) ((r : ℤ) - 2^w) z a b)
    (hn : z ∉ stableKernel F d r) :
    Residual F d (w+1) (liftWedge F v) (SquareGL.pad F u) ((r : ℤ) - 2^w) z a b := by
  have hh := Anchor.necessary hd hr ht hs hn
  refine ⟨TorusCircuits.necessary hdeg hd hr ht hh hn,he,noSplit he hdeg,
    visible hr hd ht ?_,fun _ => visible hr hd ht⟩
  intro hm
  have hz := (test_primitive (by omega) (primitive ht)).mp hm
  exact hn ((mem_kernel (primitive ht)).mpr (pick_detects (atRank_adams ht) hz))

def Remaining : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d r, 0 < w → 2*(w+1) ≤ d → Stages.Large w d r →
    ∀ (n : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) m z a b,
      FullCircuits.Data d u v w m (AlgebraicClosure k) (z,a,b) →
      Residual _ d (w+1) (liftWedge _ v) (SquareGL.pad _ u) ((r : ℤ) - 2^w) z a b →
      ∃ (s : ℕ) (p : r ≤ s), push (SquareGL.pad _ p) z ∈ Boundary _ d

theorem clears (h : Remaining) (k : Type) [Field k] (hk : Bounded.Generated k)
    (hw : 0 < w) (hd : 2*(w+1) ≤ d) (hr : Stages.Large w d r)
    (he' : Earlier (AlgebraicClosure k) (w+1)) :
    Stages.Clears (AlgebraicClosure k) w d r := by
  intro n u v z a b ht
  obtain ⟨x,y,t,hx,hclean,hsep,hsep',hfree,eb⟩ := Avoid.reduce _ u v hr.1 ht
  obtain ⟨T, g, f, _, hg, he⟩ := decompose_inside hx le_rfl
  have eq := congrArg Prod.fst he
  simp only [Prod.fst_sum, Prod.smul_fst] at eq
  rw [← sub_add_cancel z x]
  refine (stableKernel _ d r).add_mem (boundary_kernel eb) ?_
  rw [eq]
  refine (stableKernel _ d r).sum_mem fun i hi => (stableKernel _ d r).smul_mem _ ?_
  obtain ⟨hg', hz, ha, hb⟩ := hg i hi
  by_contra hn
  have hn' := FullCircuits.necessary (by omega) hr hg' (FreshCircuits.mono hclean hz ha hb)
    (fun s hs => hsep s (hz hs)) (fun s hs => hsep' s (hz hs)) (fun s hs => hfree s (hb hs)) hn
  exact hn ((kernel_iff (primitive hg'.1)).mpr (h k hk w d r hw hd hr n u v _ _ _ _ hg'
    (necessary hd (by omega) hr hg'.1 he' hn' hn)))

theorem first_suffices (h : Remaining) (k : Type) [Field k] (hk : Bounded.Generated k)
    (q : ℕ) : ∀ d, 0 < q → 2*q ≤ d → Vanishes (AlgebraicClosure k) q d := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro d hq hd
    cases q with
    | zero => omega
    | succ w =>
      by_cases hw : 0 < w
      · exact Stages.vanishes_iff.mpr (fun _ hr => clears h k hk hw hd hr
          (fun i p hi hil hp => ih i hil p hi hp))
      have hh : w = 0 := by omega
      subst w
      exact weight_one_field _ _ hd

theorem all_iff : BeilinsonSoule ↔ Remaining := by
  constructor
  · intro h k inst hk w d r hw hd hr n u v m z a b hg _
    exact (kernel_iff (primitive hg.1)).mp (Stages.clears (h _ _ _ (by omega) hd) r n u v z a b hg.1)
  intro h
  exact Stages.all_iff.mpr (fun k _ hk w d r _ hd _ =>
    Stages.clears (first_suffices h k hk (w+1) d (by omega) hd) r)

#print axioms visible
#print axioms necessary
#print axioms clears
#print axioms first_suffices
#print axioms all_iff

end WeightProof.PolarCircuits
