import AnchorBoth
import FullCircuits

/-!
Second-layer restrictions on every residual integral circuit. As in
FullCircuits, the equivalence concerns the stable primitive formulation.
No hypothesis about homological stability is needed.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget PolyRep Stable SixPoint.Elimination
open WeightProof
open scoped Classical

namespace WeightProof.Anchor

open StablePencil WitnessTransfer Stages SubgroupLayers

variable {F : Type} [Field F] {w d r n m : ℕ} {u : r ≤ n} {v : wedgeRank r ≤ n}
    {z : Chain (SquareGL F r)} {a : Chain (SquareGL F r × SquareGL F r)}
    {b : Chain (SquareGL F n)}

structure Residual {G H : Type} [Group G] [Group H] (d : ℕ) (L J : G →* H) (c : ℤ)
    (z : Chain G) (a : Chain (G × G)) (b : Chain H) : Prop where
  previous : FullCircuits.Residual d L J c z a b
  diagonal : ∀ i, Required (side G i) d a
  forward : ∀ U, Separates U L J z → Required U d b ∧ targetCount d ≤ (top U d b).card
  backward : ∀ U, Separates U J L z → Required U d b ∧ targetCount d ≤ (top U d b).card
  diagonalSize : minimum d ≤ a.support.card
  exteriorSize : exteriorMinimum d ≤ b.support.card
  jointExterior : jointMinimum d ≤ b.support.card

theorem necessary (hd : 4 ≤ d) (hr : Stages.Large w d r)
    (ht : AtRank d u v w z a b)
    (hs : FullCircuits.Residual d (liftWedge F v) (SquareGL.pad F u) ((r : ℤ) - 2^w) z a b)
    (hn : z ∉ stableKernel F d r) :
    Residual d (liftWedge F v) (SquareGL.pad F u) ((r : ℤ) - 2^w) z a b := by
  have hz : z ∈ Cycle _ d := (primitive ht).1
  have ha := ht.2.1
  have hb := ht.2.2.1
  have ea := ht.2.2.2.2.1
  have eb := ht.2.2.2.2.2
  have no : z ∉ Boundary _ d := fun h => hn (boundary_kernel h)
  have nr : push (SquareGL.pad F u) z ∉ Boundary _ d :=
    fun h => hn (pad_reflects u z (primitive ht) (boundary_kernel h))
  have hc : ((r : ℤ) - 2^w : ℤ) ≠ 0 := by
    have hh : (2 : ℤ)^w + 2 ≤ (r : ℤ) := by exact_mod_cast hr.2.2
    omega
  have hc' : (((r : ℤ) - 2^w : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hc
  have fw (U) (hu : Separates U (liftWedge F v) (SquareGL.pad F u) z) :=
    clean_exterior (p := 1) hd hc' hz hb (by rw [one_smul]; exact eb)
      hu hs.clean.2.2 hs.clean.1 (hs.layers _ hu) nr
  have nl : push (liftWedge F v) z ∉ Boundary _ d := by
    intro hL
    have hh := (Boundary _ d).sub_mem hL (show bd b ∈ Boundary _ d from ⟨b,hb,rfl⟩)
    rw [eb,sub_sub_cancel] at hh
    exact nr (((Boundary _ d).smul_mem_iff hc').mp hh)
  have hj (s) (h : s ∈ z.support) : d < (entries (s.map (SquareGL.pad F u))).card := by
    rw [Diagonal.entries_map,Finset.card_image_of_injective _ (Scalar.pad_injective F u)]
    have h' := hs.clean.1 s h
    rw [Diagonal.entries_map] at h'
    exact h'.trans_le Finset.card_image_le
  have bw (U) (hu : Separates U (SquareGL.pad F u) (liftWedge F v) z) :
      Required U d b ∧ targetCount d ≤ (top U d b).card := by
    have er : bd b = -(((r : ℤ) - 2^w : ℤ) : ℚ) • push (SquareGL.pad F u) z -
        (-1 : ℚ) • push (liftWedge F v) z := by
      rw [eb,neg_smul,neg_one_smul,sub_neg_eq_add,add_comm,sub_eq_add_neg]
    obtain ⟨hp,hq,_⟩ := clean_exterior hd (by decide : (-1 : ℚ) ≠ 0) hz hb er hu
      hs.clean.2.2 hj (hs.reverseLayers _ hu) nl
    exact ⟨hp,hq⟩
  have hh := fw _ ⟨le_rfl,hs.separated⟩
  have hcj := joint_count hd hs.free hb (bw _ ⟨le_rfl,hs.reverse⟩)
    ⟨hh.1,hh.2.1⟩ (hs.layers _ ⟨le_rfl,hs.separated⟩)
  refine ⟨hs,?_,fun U hu => ⟨(fw U hu).1,(fw U hu).2.1⟩,bw,?_,hh.2.2,hcj⟩
  · intro i
    have hp : HasCore d (panels (side _ i) d a) := by
      by_contra h
      obtain ⟨v,hv,ev,_⟩ := peel_diagonal (by omega) hz ha ea h
      exact no ⟨v,hv,ev⟩
    have h2 : 2*d ≤ (panels (side _ i) d a).card := by
      by_contra! h
      obtain ⟨v,hv,ev,_⟩ := double_diagonal (by omega) hz ha ea h
      exact no ⟨v,hv,ev⟩
    have hm := h2.trans (panel_count _ (by omega) (graded_le ha))
    refine ⟨?_,hp,h2,by omega⟩
    intro h
    obtain ⟨v,hv,ev,_⟩ := diagonal (by omega) hz ha ea h
    exact no ⟨v,hv,ev⟩
  · by_contra! h
    obtain ⟨v,hv,e,_⟩ := small_diagonal hd hz ha ea h
    exact no ⟨v,hv,e⟩

theorem degree_four_size {G H : Type} [Group G] [Group H] {L J : G →* H} {c : ℤ}
    {z : Chain G} {a : Chain (G × G)} {b : Chain H} (h : Residual 4 L J c z a b) :
    4 ≤ z.support.card ∧ 24 ≤ a.support.card ∧ 16 ≤ b.support.card ∧
      44 ≤ z.support.card + a.support.card + b.support.card := by
  have h1 := h.previous.width.2.1 (by decide)
  have h2 := le_trans (by decide : 24 ≤ minimum 4) h.diagonalSize
  have h3 := le_trans (by decide : 16 ≤ jointMinimum 4) h.jointExterior
  exact ⟨h1,h2,h3,by omega⟩

def Remaining : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d r, 0 < w → 2*(w+1) ≤ d → Stages.Large w d r →
    ∀ (n : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) m z a b,
      FullCircuits.Data d u v w m (AlgebraicClosure k) (z,a,b) →
      Residual d (liftWedge _ v) (SquareGL.pad _ u) ((r : ℤ) - 2^w) z a b →
      ∃ (s : ℕ) (p : r ≤ s), push (SquareGL.pad _ p) z ∈ Boundary _ d

theorem all_iff : BeilinsonSoule ↔ Remaining := by
  rw [FullCircuits.all_iff]
  constructor
  · intro h k inst hk w d r hw hd hr n u v m z a b hg hs
    exact h k hk w d r hw hd hr n u v m z a b hg hs.previous
  intro h k inst hk w d r hw hd hr n u v m z a b hg hs
  rw [← kernel_iff (primitive hg.1)]
  by_contra hn
  have hs' := necessary (by omega) hr hg.1 hs hn
  exact hn ((kernel_iff (primitive hg.1)).mpr (h k hk w d r hw hd hr n u v m z a b hg hs'))

#print axioms necessary
#print axioms degree_four_size
#print axioms all_iff

end WeightProof.Anchor
