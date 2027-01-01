import Diagonal
import FaceCount
import ThreeCycle

/-!
Between two separated images the exterior witness has to carry the
same nonzero homology class through every intermediate coset count.
The argument applies to every intermediate subgroup that still separates
the images. It does not require the subgroup to admit a retraction.
-/
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal
open scoped Classical

namespace WeightProof.SubgroupLayers

variable {G H : Type} [Group G] [Group H] {d k : ℕ} {L J : G →* H}
  {p q : ℚ} {z : Chain G} {b : Chain H} {U : Subgroup H}

def high (U : Subgroup H) (k : ℕ) (s : Slat H) : Prop :=
  ∃ E ⊆ entries s, k ≤ E.card ∧ ∀ x ∈ E, ∀ y ∈ E, x*y⁻¹ ∈ U

private theorem translate {s : Slat H} (h : high U k s) (a : H) : high U k (s.tag a) := by
  obtain ⟨E, hE, hk, hs⟩ := h
  refine ⟨E.image (· * a), ?_, ?_, ?_⟩
  · rw [tag, entries_map]
    exact Finset.image_mono (· * a) hE
  · rwa [Finset.card_image_of_injective _ (fun _ _ => mul_right_cancel)]
  · intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    simpa [mul_inv_rev, ← mul_assoc] using hs u hu v hv

private theorem up {s t : Slat H} (ht : s.Touches t) (h : high U k t.core) :
    high U k s := by
  have hc := translate h t.head
  rw [tag_core] at hc
  obtain ⟨E, hE, hk, hs⟩ := hc
  exact ⟨E, fun _ hx => mem_entries.mpr (vertex_up ht (mem_entries.mp (hE hx))), hk, hs⟩

private theorem down {s t : Slat H} (ht : s.Touches t) (h : high U (k+1) s) :
    high U k t.core := by
  obtain ⟨E, hE, hk, hs⟩ := h
  obtain ⟨v, hv⟩ := missing ht
  apply translate (s := t) (a := t.head⁻¹)
  refine ⟨E.erase v, ?_, ?_, fun x hx y hy =>
    hs x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩
  · intro x hx
    obtain ⟨hn, he⟩ := Finset.mem_erase.mp hx
    exact mem_entries.mpr ((hv x (mem_entries.mp (hE he))).resolve_left hn)
  · rw [Finset.card_erase_eq_ite]
    split <;> omega

def Separates (U : Subgroup H) (L J : G →* H) (z : Chain G) : Prop :=
  J.range ≤ U ∧ ∀ s ∈ z.support, ∀ x ∈ entries s, ∀ y ∈ entries s,
    L (x * y⁻¹) ∈ U → x = y

private theorem cut (hs : Separates U L J z)
    (hz : ∀ s ∈ z.support, d < (entries (s.map J)).card)
    (eb : bd b = p • push L z - q • push J z) (hk : 2 ≤ k) (hm : k ≤ d+1) :
    (bd b).filter (high U k) = -(q • push J z) := by
  have hL : (p • push L z).filter (high U k) = 0 := by
    refine (Finsupp.filter_eq_zero_iff _ _).mpr ?_
    rintro t ⟨E,hE,hk',hp⟩
    by_contra hn
    have hmem : t ∈ (z.mapDomain (Slat.map L)).support := Finsupp.support_smul (Finsupp.mem_support_iff.mpr hn)
    obtain ⟨s, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
    rw [entries_map] at hE
    have hh : E.card ≤ 1 := Finset.card_le_one.mpr (by
      intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (hE hx)
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hE hy)
      exact congrArg L (hs.2 _ ht u hu v hv (by simpa using hp _ hx _ hy)))
    omega
  have hJ : (q • push J z).filter (high U k) = q • push J z := by
    refine (Finsupp.filter_eq_self_iff _ _).mpr ?_
    intro t ht
    have ht' : t ∈ (z.mapDomain (Slat.map J)).support := Finsupp.support_smul (Finsupp.mem_support_iff.mpr ht)
    obtain ⟨s, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht')
    refine ⟨_, Finset.Subset.refl _, hm.trans (hz _ hu), ?_⟩
    · intro x hx y hy
      rw [entries_map] at hx hy
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
      exact hs.1 ⟨u * v⁻¹, by simp⟩
  rw [eb, Finsupp.filter_sub, hL, hJ, zero_sub]

/-- If the entire witness lies above a separating cut, its low
boundary component vanishes. -/
theorem above (hs : Separates U L J z)
    (hz : ∀ s ∈ z.support, d < (entries (s.map J)).card)
    (eb : bd b = push L z - q • push J z) (hk : 2 ≤ k) (hm : k ≤ d+1)
    (hall : ∀ s ∈ b.support, high U (k+1) s) : push L z = 0 := by
  have he : (bd b).filter (high U k) = bd b := by
    refine (Finsupp.filter_eq_self_iff _ _).mpr ?_
    intro t ht
    obtain ⟨s,hs,v,hv,rfl⟩ := face_of_boundary ht
    exact down hv (hall _ hs)
  have hc := cut (p := 1) (q := q) (b := b) hs hz (by rw [one_smul]; exact eb) hk hm
  rw [he,eb,sub_eq_add_neg] at hc
  exact add_right_cancel (hc.trans (zero_add _).symm)

def seam (U : Subgroup H) (k : ℕ) (b : Chain H) :=
  bd (b.filter (high U k)) - (bd b).filter (high U k)

theorem location {t : Slat H} (ht : t ∈ (seam U (k+1) b).support) :
    high U k t ∧ ¬ high U (k+1) t ∧
    ∃ s ∈ b.support, high U (k+1) s ∧ ¬ high U (k+2) s ∧
      ∃ v, s.Touches v ∧ v.core = t := by
  let P := high U (k+1)
  have hn : ¬ P t := by
    intro hp
    have hc : bd (b.filter (fun s => ¬P s)) t = 0 := by
      by_contra hq
      obtain ⟨s,hs,v,hv,rfl⟩ := face_of_boundary hq
      rw [Finsupp.support_filter] at hs
      exact (Finset.mem_filter.mp hs).2 (up hv hp)
    apply Finsupp.mem_support_iff.mp ht
    change (bd (b.filter P) - (bd b).filter P) t = 0
    rw [Finsupp.sub_apply, Finsupp.filter_apply_pos _ _ hp]
    have he := congrArg bd (Finsupp.filter_add_filter_not b P)
    rw [map_add] at he
    rw [← he, Finsupp.add_apply, hc, add_zero, sub_self]
  have hb : bd (b.filter P) t ≠ 0 := by
    have h := Finsupp.mem_support_iff.mp ht
    change (bd (b.filter P) - (bd b).filter P) t ≠ 0 at h
    rwa [Finsupp.sub_apply, Finsupp.filter_apply_neg _ _ hn, sub_zero] at h
  obtain ⟨s,hs,v,hv,rfl⟩ := face_of_boundary hb
  rw [Finsupp.support_filter] at hs
  obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hs
  exact ⟨down hv hp, hn, s, hs, hp, fun q => hn (down hv q), v, hv, rfl⟩

def Wide (d : ℕ) (x : Chain H) : Prop :=
  d+2 ≤ 3*x.support.card ∧ (Even d → 4 ≤ x.support.card) ∧
  ∃ t ∈ x.support, d < (entries t).card

theorem wide {x : Chain H} (hd : 4 ≤ d) (hx : x ∈ Cycle H d)
    (hn : x ∉ Boundary H d) : Wide d x := by
  have hex : ∃ t ∈ x.support, d < (entries t).card := by
    by_contra! h
    obtain ⟨v,hv,e,_⟩ := Degenerate.fill hx h
    exact hn ⟨v,hv,e⟩
  obtain ⟨t,ht,he⟩ := hex
  refine ⟨FaceCount.lower_bound (by omega) hx ht he, ?_, t, ht, he⟩
  intro heven
  by_contra! hs
  obtain ⟨v,hv,e,_⟩ := ThreeCycle.fill hd heven hx (by omega)
  exact hn ⟨v,hv,e⟩

theorem through (hd : 4 ≤ d) (hc : q ≠ 0)
    (hz : z ∈ Cycle G d) (hb : b ∈ Graded H (d+1))
    (eb : bd b = p • push L z - q • push J z)
    (hs : Separates U L J z) (hf : ∀ s ∈ z.support, d < (entries (s.map J)).card)
    (hn : push J z ∉ Boundary H d) (hk : 2 ≤ k) (hm : k ≤ d+1) :
    Wide d (seam U k b) := by
  have hh : b.filter (high U k) ∈ Graded H (d+1) := by
    apply (Finsupp.mem_supported _ _).mpr
    rw [Finsupp.support_filter]
    intro t ht
    exact (Finsupp.mem_supported _ _).mp hb (Finset.mem_filter.mp ht).1
  have he : bd (b.filter (high U k)) ∈ Boundary H d := ⟨_, hh, rfl⟩
  rw [seam, cut hs hf eb hk hm, sub_neg_eq_add]
  apply wide hd ((Cycle H d).add_mem (boundary_le he) ((Cycle H d).smul_mem _ (push_cycle J hz)))
  intro h
  have h' := (Boundary ..).sub_mem h he
  rw [add_sub_cancel_left] at h'
  exact hn (((Boundary H d).smul_mem_iff hc).mp h')

theorem many (h : ∀ k, 2 ≤ k → k ≤ d+1 → Wide d (seam U k b)) :
    d ≤ b.support.card := by
  have hslot (i : Fin d) : ∃ s : ↥b.support, high U (i.val+2) s.val ∧
      ¬ high U (i.val+3) s.val := by
    obtain ⟨t,ht,_⟩ := (h (i.val+2) (by omega) (by omega)).2.2
    obtain ⟨_,_,s,hs,h1,h2,_⟩ := location ht
    exact ⟨⟨s,hs⟩,h1,h2⟩
  choose f hf using hslot
  have aux (i j : Fin d) (he : f i = f j) : i.val ≤ j.val := by
    by_contra! hn
    obtain ⟨E,hE,hk,hs⟩ := (hf i).1
    rw [he] at hE
    exact (hf j).2 ⟨E,hE,by omega,hs⟩
  have hi : Function.Injective f := fun i j he => Fin.ext (le_antisymm (aux i j he) (aux j i he.symm))
  simpa using Fintype.card_le_of_injective f hi

#print axioms above
#print axioms location
#print axioms wide
#print axioms through
#print axioms many

end WeightProof.SubgroupLayers
