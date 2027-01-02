import AnchorShort
import SubgroupLayers

/-!
A second-layer test for an arbitrary pair of group homomorphisms.
No retraction of the chosen subgroup is required. The surviving class
must be nonzero in the ambient group.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

open WeightProof.SubgroupLayers

variable {G H : Type} [Group G] [Group H] {d k : ℕ} {L J : G →* H}
  {p q : ℚ} {z : Chain G} {b : Chain H} {U : Subgroup H}

theorem transverse (hs : Separates U L J z) (s) (hz : s ∈ z.support) : Thin U (s.map L) := by
  unfold Thin
  rw [entries_map]
  intro a ha b hb h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  exact congrArg L (hs.2 s hz x hx y hy (by rwa [map_mul,map_inv]))

theorem exterior_equations (hd : 2 ≤ d) (hz : z ∈ Cycle G d)
    (eb : bd b = p • push L z - q • push J z) (hs : Separates U L J z) :
    liftFace U d (bd b) = 0 ∧
    alternate d (select U (bd b)) = alternate d (-(q • push J z)) := by
  obtain ⟨e1,e2⟩ := ignore_push hd (graded_le hz.1) (transverse hs)
  obtain ⟨f1,f2⟩ := keep_push d z hs.1
  simp only [eb,map_sub,map_smul,e1,f1,e2,f2,smul_zero,sub_zero,zero_sub,map_neg,and_self]

structure Required (U : Subgroup H) (d : ℕ) (b : Chain H) : Prop where
  unaligned : ¬ AlignedOn U d b
  core : HasCore d (panels U d b)
  panelSize : 2*d ≤ (panels U d b).card
  multiplicity : d ≤ (b.support.filter (Layer U d)).card

theorem exterior (hd : 3 ≤ d) (hq : q ≠ 0) (hz : z ∈ Cycle G d) (hb : b ∈ Graded H (d+1))
    (eb : bd b = p • push L z - q • push J z) (hs : Separates U L J z)
    (hn : push J z ∉ Boundary H d) : Required U d b := by
  have ht := (Cycle H d).neg_mem ((Cycle H d).smul_mem q (push_cycle J hz))
  have no : -(q • push J z) ∉ Boundary H d := by
    intro hh
    exact hn (((Boundary H d).smul_mem_iff hq).mp ((Boundary H d).neg_mem_iff.mp hh))
  obtain ⟨h0,h1⟩ := exterior_equations (by omega) hz eb hs
  have hp : HasCore d (panels U d b) := by
    by_contra h
    obtain ⟨v,hv,ev,_⟩ := peel hd (graded_le hb) ht h h0 (congrArg N h1)
    exact no ⟨v,hv,ev⟩
  have hs' : 2*d ≤ (panels U d b).card := by
    by_contra! h
    obtain ⟨v,hv,ev,_⟩ := double_fill hd (graded_le hb) ht h h0 (congrArg N h1)
    exact no ⟨v,hv,ev⟩
  have hh := hs'.trans (panel_count U hd (graded_le hb))
  refine ⟨?_,hp,hs',by omega⟩
  intro h
  obtain ⟨v,hv,ev,_⟩ := fill hd (graded_le hb) ht h h0 (congrArg N h1)
  exact no ⟨v,hv,ev⟩

private theorem smaller_high {k l : ℕ} {s : Slat H} (h : high U k s) (h' : l ≤ k) :
    high U l s := by
  obtain ⟨E,hE,hk,he⟩ := h
  exact ⟨E,hE,h'.trans hk,he⟩

theorem exterior_count (hd : 3 ≤ d) (hp : Required U d b)
    (h : ∀ k, 2 ≤ k → k ≤ d+1 → Wide d (seam U k b)) :
    2*d-1 ≤ b.support.card := by
  let V := b.support.filter (Layer U d)
  let T := b.support \ V
  let f (i : Fin (d-1)) := if i.val+2 < d then i.val+2 else d+1
  have hf (i : Fin (d-1)) : 2 ≤ f i ∧ f i ≤ d+1 ∧ f i ≠ d := by
    unfold f
    split <;> omega
  have hf' : Function.Injective f := by
    intro i j he
    unfold f at he
    split_ifs at he <;> exact Fin.ext (by omega)
  have pick (i : Fin (d-1)) :
      ∃ s : ↥T, high U (f i) s.val ∧ ¬ high U (f i+1) s.val := by
    obtain ⟨h1,h2,h3⟩ := hf i
    obtain ⟨t,ht,_⟩ := (h _ h1 h2).2.2
    have e : f i = (f i-1)+1 := by omega
    rw [e] at ht
    obtain ⟨_,_,s,hs,hh,hn,_⟩ := location ht
    rw [← e] at hh
    rw [show f i-1+2 = f i+1 by omega] at hn
    refine ⟨⟨s,Finset.mem_sdiff.mpr ⟨hs,?_⟩⟩,hh,hn⟩
    intro hv
    have hl := (Finset.mem_filter.mp hv).2
    rcases lt_or_gt_of_ne h3 with hl' | hl'
    · exact hn (smaller_high hl.2.1 (by omega))
    exact hl.2.2 (smaller_high hh (by omega))
  choose g hg using pick
  have inj : Function.Injective g := by
    intro i j he
    have hi := hg i
    rw [he] at hi
    apply hf'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact hi.2 (smaller_high (hg j).1 hl)
    exact (hg j).2 (smaller_high hi.1 hl)
  have hcard := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin,Fintype.card_coe] at hcard
  have hsub : V ⊆ b.support := Finset.filter_subset _ _
  unfold T at hcard
  rw [Finset.card_sdiff_of_subset hsub] at hcard
  have hb : d ≤ V.card := hp.multiplicity
  omega

#print axioms transverse
#print axioms exterior_equations
#print axioms exterior
#print axioms exterior_count

end WeightProof.Anchor
