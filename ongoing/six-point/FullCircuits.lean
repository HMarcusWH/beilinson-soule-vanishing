import StableBounds
import Survivors
import SubgroupLayers
import Avoid
import PaddedOverlap
import PrivateFace

/-!
A support reduction for the entire stable primitive statement, with no
assumption about injectivity in homological stability. The output may
be padded further. The cost of improving representatives before circuit
elimination is immaterial here, since the budget is universally quantified.
-/
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open Stable PolyRep SixPoint SixPoint.Elimination SixPoint.Diagonal
open scoped Classical

namespace WeightProof.FullCircuits

open StablePencil WitnessTransfer Stages SubgroupLayers

variable {F : Type} [Field F] {w d r n m : ℕ} {u : r ≤ n} {v : wedgeRank r ≤ n}
    {z : Chain (SquareGL F r)} {a : Chain (SquareGL F r × SquareGL F r)}
    {b : Chain (SquareGL F n)}

abbrev Data (d : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) (w m : ℕ) (F : Type) [Field F] :=
  Generator m d (liftWedge F v) (SquareGL.pad F u) ((r : ℤ) - 2^w)

structure Residual {G H : Type} [Group G] [Group H] (d : ℕ) (L J : G →* H) (c : ℤ)
    (z : Chain G) (a : Chain (G × G)) (b : Chain H) : Prop where
  clean : FreshCircuits.Clean d L z a b
  separated : CosetColors.Separated L J z
  reverse : CosetColors.Separated J L z
  disjoint : Disjoint (push L z).support (push J z).support
  width : Wide d z
  dense : Survivors.Dense d a
  crossing : ∀ i k, 2 ≤ k → k ≤ d+1 → ∃ s ∈ a.support, FullFaces.crossing d k i s
  diagonal : ∀ q, d = 2*q → 7*q-1 ≤ a.support.card ∧
    Harmonic.bound q 0 ≤ a.support.card ∧ q+1 ≤ z.support.card
  sources : Even d → ∀ i, 4 ≤ (PureCut.sources a i).card
  lower : Even d → 2*d+8 ≤ a.support.card
  interior : 2*(d-2) ≤ (a.support.filter fun s => ∀ j, s ∉ PureCut.sources a j).card
  components : ¬ Survivors.Cuttable d z a
  exterior : d ≤ b.support.card
  layers : ∀ U, Separates U L J z → ∀ k, 2 ≤ k → k ≤ d+1 → Wide d (seam U k b)
  reverseLayers : ∀ U, Separates U J L z → ∀ k, 2 ≤ k → k ≤ d+1 → Wide d (seam U k b)
  free : Avoid.Free L J b
  unsplit : ∀ M, ¬ PaddedOverlap.Split L J d M b
  holonomy : ∀ U : Subgroup H, ∀ [Fintype U], U ≤ J.range → ¬ Gauge.Holonomy b U
  shared : ¬ PrivateFace.Isolated d J b
  rigid : ¬ Relabel.Test d L J c z b
  family : ∀ M, ¬ Relay.Test M L J c z b
  scalar : c.natAbs ≤ PencilWitness.cost (z.support.card + a.support.card + b.support.card) d
  spectrum : ∃ T : Finset ℤ, (∀ t, t ∈ T ↔ RankDrop.Singular d L J z a b t) ∧
    T.card ≤ z.support.card ∧ (0 < d → Even d → T.card < z.support.card)

private theorem transport (v : wedgeRank r ≤ n) (x : Chain (SquareGL F r))
    (h : x ∈ stableKernel F d r) : push (liftWedge F v) x ∈ stableKernel F d n := by
  rw [liftWedge, ← push_push]
  obtain ⟨y,hy,hy'⟩ := wedge_preserves x h
  change ι _ (pcl d y) = 0 at hy
  change y.val = push ((wedge r).gl F) x at hy'
  rw [← hy']
  apply (mem_kernel (push_primitive _ y.prop)).mpr
  change ι n (pcl d (pushPrimitive d (SquareGL.pad F v) y)) = 0
  rw [← pfwd_pcl, compat]
  exact hy

theorem necessary [IsAlgClosed F] (hd : 4 ≤ d) (hr : Large w d r)
    (h : Data d u v w m F (z,a,b)) (hf : FreshCircuits.Clean d (liftWedge F v) z a b)
    (hs : CosetColors.Separated (liftWedge F v) (SquareGL.pad F u) z)
    (hs' : CosetColors.Separated (SquareGL.pad F u) (liftWedge F v) z)
    (hfree : Avoid.Free (liftWedge F v) (SquareGL.pad F u) b)
    (hn : z ∉ stableKernel F d r) :
    Residual d (liftWedge F v) (SquareGL.pad F u) ((r : ℤ) - 2^w) z a b := by
  have ht : AtRank d u v w z a b := h.1
  have hz : z ∈ Cycle _ d := (primitive ht).1
  have ha := ht.2.1
  have ea := ht.2.2.2.2.1
  have hb := ht.2.2.1
  have eb := ht.2.2.2.2.2
  have no : z ∉ Boundary _ d := fun h => hn (boundary_kernel h)
  have nr : push (SquareGL.pad F u) z ∉ Boundary _ d :=
    fun h => hn (pad_reflects u z (primitive ht) (boundary_kernel h))
  have hj := Scalar.pad_injective F u
  have h2 : 2 ≤ ((r : ℤ) - 2^w : ℤ).natAbs := by
    have := hr.2.2
    have hh : (2 : ℤ)^w + 2 ≤ (r : ℤ) := by exact_mod_cast this
    omega
  have hc : ((r : ℤ) - 2^w : ℤ) ≠ 0 := by omega
  have hc' : (((r : ℤ) - 2^w : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hc
  have hall (U) (hu : Separates U (liftWedge F v) (SquareGL.pad F u) z)
      (k : ℕ) (hk : 2 ≤ k) (hm : k ≤ d+1) : Wide d (seam U k b) := by
    refine through (p := 1) (q := (((r : ℤ) - 2^w : ℤ) : ℚ)) hd
      (by exact_mod_cast hc) hz hb (by rw [one_smul]; exact eb) hu ?_ nr hk hm
    intro s hsz
    rw [entries_map, Finset.card_image_of_injective _ hj]
    have h' := hf.1 s hsz
    rw [entries_map] at h'
    exact h'.trans_le Finset.card_image_le
  have hcross : ∀ i k, 2 ≤ k → k ≤ d+1 → ∃ s ∈ a.support, FullFaces.crossing d k i s := by
    intro i k hk hm
    by_contra! hsmall
    obtain ⟨y,hy,e,_⟩ := FullFaces.fill hk hm hz ha ea hsmall
    exact no ⟨y,hy,e⟩
  have hsource (he : Even d) (i : Fin 3) : 4 ≤ (PureCut.sources a i).card := by
    by_contra! hsmall
    obtain ⟨y,hy,e,_⟩ := Fifteen.sparse hd he hz ha ea i (by omega)
    exact no ⟨y,hy,e⟩
  have split (M : ℕ) : ¬ PaddedOverlap.Split (liftWedge F v) (SquareGL.pad F u) d M b :=
    fun h => no (PaddedOverlap.fill hr.1 (by omega) hc ht h)
  refine ⟨hf,hs,hs',CosetColors.disjoint (by omega) hs hf.1,wide hd hz no,?_,hcross,?_,hsource,?_,
    FullFaces.many_unused (by omega) ha (fun i k hk hm => hcross i k (by omega) (by omega)),?_,
    many (hall _ ⟨le_rfl,hs⟩),hall,?_,hfree,split,?_,?_,?_,?_,?_,?_⟩
  · intro i
    by_contra! hsmall
    obtain ⟨y,hy,e,_⟩ := TopLayer.fill_sparse hd hz ha ea hsmall
    exact no ⟨y,hy,e⟩
  · rintro q rfl
    refine ⟨?_,?_,?_⟩
    · by_contra! hsmall
      obtain ⟨y,hy,e,_⟩ := Seven.fill (q := q) (by omega) hz ha ea hsmall
      exact no ⟨y,hy,e⟩
    · by_contra! hsmall
      obtain ⟨y,hy,e,_⟩ := Harmonic.clean (q := q) (by omega) hz ha ea hf.2.1 hsmall
      exact no ⟨y,hy,e⟩
    · obtain ⟨t,ht,he⟩ := (wide hd hz no).2.2
      exact (Seven.width _ (by omega : 2 ≤ q) z hz t ht he).trans (Finset.card_filter_le ..)
  · intro he
    by_contra! hsmall
    obtain ⟨i,hi⟩ := Fourteen.few hd ha (fun i k hk hm => hcross i k (by omega)
      (by omega)) (by omega)
    exact (hsource he i).not_gt (Nat.lt_succ_of_le hi)
  · rintro ⟨ι,fi,de,lab,col,lev,hl,hh,hg⟩
    obtain ⟨y,hy,e,_⟩ := Components.fill hz ha ea hl hh hg
    exact no ⟨y,hy,e⟩
  · intro U hu k hk hm
    have nl : push (liftWedge F v) z ∉ Boundary _ d := by
      intro hL
      have hh := (Boundary _ d).sub_mem hL (show bd b ∈ Boundary _ d from ⟨b,hb,rfl⟩)
      rw [eb, sub_sub_cancel] at hh
      exact nr (((Boundary _ d).smul_mem_iff hc').mp hh)
    refine through (p := -(((r : ℤ) - 2^w : ℤ) : ℚ)) (q := -1) hd
      (by decide) hz hb ?_ hu hf.1 nl hk hm
    rw [eb,neg_smul,neg_one_smul,sub_neg_eq_add,add_comm,sub_eq_add_neg]
  · intro U fin hU hhol
    have ne : z ≠ 0 := fun h => no (h ▸ (Boundary _ d).zero_mem)
    exact split _ (PaddedOverlap.padded (Gauge.circuit U hU hb h.2.2.2 ne hhol))
  · intro hi
    obtain ⟨t,ht,he⟩ := (wide hd hz no).2.2
    exact he.not_ge (PrivateFace.repeated_of_isolated hd hj h2 hb eb hi _ ht)
  · intro ht'
    obtain ⟨y,hy,e,_⟩ := Relabel.sharp hz hb eb ht'
    exact no ⟨y,hy,e⟩
  · intro M ht'
    obtain ⟨y,hy,e,_⟩ := Relay.fill hb eb ht'
    exact no ⟨y,hy,e⟩
  · exact le_of_not_gt fun hbig => hn (PencilWitness.eliminate
      (stableKernel F d r) (stableKernel F d n) boundary_kernel (transport v)
      (pad_reflects u) ht le_rfl hbig)
  · exact RankDrop.exceptional (stableKernel F d r) (stableKernel F d n)
      boundary_kernel (transport v) (pad_reflects u) h.2.2.2 hn

def Remaining : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d r, 0 < w → 2*(w+1) ≤ d → Large w d r →
    ∀ (n : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) m z a b,
      Data d u v w m (AlgebraicClosure k) (z,a,b) →
      Residual d (liftWedge _ v) (SquareGL.pad _ u) ((r : ℤ) - 2^w) z a b →
      ∃ (s : ℕ) (p : r ≤ s), push (SquareGL.pad _ p) z ∈ Boundary _ d

theorem all_iff : BeilinsonSoule ↔ Remaining := by
  rw [Stages.all_iff]
  constructor
  · intro h k inst hk w d r hw hd hr n u v m z a b hg _
    exact (kernel_iff (primitive hg.1)).mp (h k hk w d r hw hd hr n u v z a b hg.1)
  intro h k inst hk w d r hw hd hr n u v z a b ht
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
  have hn' := necessary (by omega) hr hg' (FreshCircuits.mono hclean hz ha hb)
    (fun s hs => hsep s (hz hs)) (fun s hs => hsep' s (hz hs)) (fun s hs => hfree s (hb hs)) hn
  exact hn ((kernel_iff (primitive hg'.1)).mpr (h k hk w d r hw hd hr n u v _ _ _ _ hg' hn'))

#print axioms necessary
#print axioms all_iff

end WeightProof.FullCircuits
