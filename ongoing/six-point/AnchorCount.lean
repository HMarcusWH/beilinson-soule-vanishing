import AnchorPeel
import Fifteen

/-!
Count the pure-face sources and the second layer in all three directions.
The intermediate factor crossings of sizes 4 through d-1 are extra.
Size three may intersect a second layer and is deliberately omitted.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

open SixPoint.PureCut SixPoint.MixedFaces SixPoint.FullFaces

variable {G : Type} [Group G] {i j : Fin 3} {z : Chain G} {a : Chain (G × G)}
variable {d k q : ℕ} {s : Slat (G × G)}

theorem distinct (hs : s.len = d+1) (hi : large i d s) (hj : large j 4 s) : i = j := by
  by_contra hn
  obtain ⟨E,hE,hk,he⟩ := hi
  obtain ⟨F,hF,hl,hf⟩ := hj
  have hc : (E ∩ F).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hxe,hxf⟩ := Finset.mem_inter.mp hx
    obtain ⟨hye,hyf⟩ := Finset.mem_inter.mp hy
    exact meet hn (he x hxe y hye) (hf x hxf y hyf)
  have := Finset.card_union_add_card_inter E F
  have := (Finset.card_le_card (Finset.union_subset hE hF)).trans (entries_le s)
  omega

theorem unused_layer (hd : 3 ≤ d) (hc : Layer (side G i) d s) (j : Fin 3) :
    s ∉ sources a j := by
  intro h
  have e := source_color h (smaller ((large_iff ..).mp hc.2.1) hd)
  subst j
  obtain ⟨_,_,_,t,_,ht,he⟩ := Finset.mem_filter.mp h
  obtain ⟨x,hx⟩ := missing ht
  have hs : entries s ⊆ insert x (entries t) := fun y hy =>
    Finset.mem_insert.mpr ((hx y (mem_entries.mp hy)).imp_right mem_entries.mpr)
  have hcard := hc.1.trans ((Finset.card_le_card hs).trans (Finset.card_insert_le ..))
  apply hc.2.2
  exact (large_iff ..).mpr ⟨entries t,subset_touch ht,by omega,pure_face he⟩

def reserved (a : Chain (G × G)) (d : ℕ) (i : Fin 3) :=
  sources a i ∪ a.support.filter (Layer (side G i) d)

theorem reserved_sub : reserved a d i ⊆ a.support :=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem reserved_large (hd : 3 ≤ d) (h : s ∈ reserved a d i) : large i 3 s := by
  rcases Finset.mem_union.mp h with h | h
  · exact (Finset.mem_filter.mp h).2.1
  exact smaller ((large_iff ..).mp (Finset.mem_filter.mp h).2.2.1) hd

theorem reserved_disjoint (hd : 4 ≤ d) (ha : a ∈ Graded (G × G) (d+1))
    (hi : s ∈ reserved a d i) (hj : s ∈ reserved a d j) : i = j := by
  have hl : s.len = d+1 := ((Finsupp.mem_supported _ _).mp ha (reserved_sub hi)).1
  rcases Finset.mem_union.mp hi with h | h
  · exact (source_color h (reserved_large (by omega) hj)).symm
  rcases Finset.mem_union.mp hj with h' | h'
  · exact source_color h' (reserved_large (by omega) hi)
  exact distinct hl ((large_iff ..).mp (Finset.mem_filter.mp h).2.2.1)
    (smaller ((large_iff ..).mp (Finset.mem_filter.mp h').2.2.1) hd)

theorem outside_reserved (hl : s.len = d+1) (hc : crossing d k i s) (hk : 4 ≤ k)
    (hk' : k < d) (j : Fin 3) : s ∉ reserved a d j := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact unused hc (by omega) hk'.le j h
  have hj := (large_iff ..).mp (Finset.mem_filter.mp h).2.2.1
  have e := distinct hl hj (smaller hc.1 hk)
  subst j
  exact maximum hc (smaller hj hk')

theorem intermediate (ha : a ∈ Graded (G × G) (d+1))
    (h : ∀ i k, 4 ≤ k → k < d → ∃ s ∈ a.support, crossing d k i s) :
    2*(d-4) ≤ (a.support \ Finset.univ.biUnion (reserved a d)).card := by
  let T := a.support \ Finset.univ.biUnion (reserved a d)
  let c (b : Bool) : Fin 3 := if b then 1 else 2
  have hit (x : Bool × Fin (d-4)) : ∃ t : ↥T, crossing d (x.2.val+4) (c x.1) t.val := by
    obtain ⟨s,hs,hc⟩ := h (c x.1) (x.2.val+4) (by omega) (by omega)
    have hl : s.len = d+1 := ((Finsupp.mem_supported _ _).mp ha hs).1
    refine ⟨⟨s,Finset.mem_sdiff.mpr ⟨hs,?_⟩⟩,hc⟩
    intro ht
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ht
    exact outside_reserved hl hc (by omega) (by omega) j hj
  choose f hf using hit
  have inj : Function.Injective f := by
    intro x y he
    have hy := hf y
    rw [← he] at hy
    have hl : (f x).val.len = d+1 := ((Finsupp.mem_supported _ _).mp ha
      (Finset.mem_sdiff.mp (f x).property).1).1
    have eb : x.1 = y.1 := by
      by_contra hn
      refine exclude (j := c y.1) hl (hf x) ?_ (smaller hy.1 (by omega))
      intro u v
      cases hx : x.1 <;> cases hy' : y.1 <;>
        simp [hx,hy',c,same,proj] at hn ⊢
    rw [← eb] at hy
    refine Prod.ext eb (Fin.ext ?_)
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact maximum (hf x) (smaller hy.1 (by omega))
    · exact maximum hy (smaller (hf x).1 (by omega))
  have hb := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe] at hb

def threshold (d w : ℕ) := 2*(d-4) + 3*(w + d)

theorem count_all (hd : 4 ≤ d) (ha : a ∈ Graded (G × G) (d+1))
    (h : ∀ i k, 4 ≤ k → k < d → ∃ s ∈ a.support, crossing d k i s)
    {w : ℕ} (hs : ∀ i, w ≤ (sources a i).card)
    (hc : ∀ i, d ≤ (a.support.filter (Layer (side G i) d)).card) :
    threshold d w ≤ a.support.card := by
  let T := Finset.univ.biUnion (reserved a d)
  have hT : T ⊆ a.support := by
    intro s hh
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hh
    exact reserved_sub hi
  have dis : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (reserved a d) := by
    intro i _ j _ hn
    exact Finset.disjoint_left.mpr fun _ hi hj => hn (reserved_disjoint hd ha hi hj)
  have hk (i : Fin 3) : w + d ≤ (reserved a d i).card := by
    have dd : Disjoint (sources a i) (a.support.filter (Layer (side G i) d)) :=
      Finset.disjoint_left.mpr fun _ hi hj =>
        unused_layer (by omega) (Finset.mem_filter.mp hj).2 i hi
    rw [reserved,Finset.card_union_of_disjoint dd]
    have := hc i
    exact Nat.add_le_add (hs i) (by omega)
  have ht : 3*(w + d) ≤ T.card := by
    unfold T
    rw [Finset.card_biUnion dis]
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hk i)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using hb
  have hi : 2*(d-4) ≤ (a.support \ T).card := intermediate ha h
  rw [Finset.card_sdiff_of_subset hT] at hi
  have := Finset.card_le_card hT
  unfold threshold
  omega

#print axioms distinct
#print axioms unused_layer
#print axioms reserved_sub
#print axioms reserved_large
#print axioms reserved_disjoint
#print axioms outside_reserved
#print axioms intermediate
#print axioms count_all

end WeightProof.Anchor
