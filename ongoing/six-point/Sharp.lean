import Diagonal

/-!
# The two largest mixed coset sizes

A simplex with all but one of its vertices in a fixed coset has many
faces which still meet that coset and retain the outsider. They cannot
be absorbed by a single simplex at the next lower level.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.SmallBudget WeightProof
open scoped Classical

namespace SixPoint.Sharp

variable {G X : Type} {q d : ℕ}

private theorem puncture {s : Slat X} (hs : (entries s).card = s.len + 1)
    (hp : 0 < s.len) {x : X} (hx : x ∈ entries s) :
    ∃ t, s.bord t ≠ 0 ∧ x ∉ entries t := by
  induction s with
  | tip => simp [len] at hp
  | add v s ih =>
    rw [entries, len] at hs
    have hc := entries_le s
    have hv : v ∉ entries s := by
      intro he
      rw [Finset.card_insert_of_mem he] at hs
      omega
    rw [entries] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · refine ⟨s, ?_, hv⟩
      have hzero : (s.bord.mapDomain (add x)) s = 0 := by
        by_contra hn
        obtain ⟨t, _, he⟩ := Finset.mem_image.mp
          (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hn))
        exact hv (by rw [← he, entries]; exact Finset.mem_insert_self ..)
      have hn : tip x ≠ s := fun he => hv (by rw [← he, entries]; simp)
      rw [bord, Finsupp.sub_apply, Finsupp.sub_apply, hzero, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Ne.symm hn)]
      simp
    · have hne : x ≠ v := by rintro rfl; contradiction
      by_cases hn : 0 < s.len
      · obtain ⟨t, ht, ht'⟩ := ih (by rw [Finset.card_insert_of_notMem hv] at hs; omega) hn hx
        refine ⟨add v t, ?_, by simp [entries, hne, ht']⟩
        have hne' : add v t ≠ s := fun he => hv (by rw [← he, entries]; simp)
        have hi : Function.Injective (add v) := by intro a b e; exact (add.inj e).2
        rw [bord, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_eq_of_ne hne',
          Finsupp.mapDomain_apply_of_injective hi, Finsupp.single_eq_of_ne (by simp)]
        simpa using ht
      · cases s with
        | add => simp [len] at hn
        | tip a =>
          simp [entries] at hx
          subst a
          exact ⟨tip v, by simp [bord, aug, Ne.symm hne], by simp [entries, hne]⟩

variable [Group G] {i : Fin 3} {s : Slat (G × G)} {a : Chain (G × G)} {z : Chain G}

private theorem trans_same {x y w : G × G} (h : same i x y) (h' : same i y w) :
    same i x w := by
  fin_cases i <;> simp [same] at *
  · calc
      _ = x.1*y.1⁻¹*(y.1*w.1⁻¹) := by simp [← mul_assoc]
      _ = _ := by rw [h, h']; simp [← mul_assoc]
  · exact h.trans h'
  · exact h.trans h'

theorem coset (i : Fin 3) (E : Finset (G × G)) (x : G × G)
    (h : ∀ a ∈ E, ∀ b ∈ E, same i a b) (hx : ∃ b ∈ E, same i x b) :
    ∀ a ∈ insert x E, ∀ b ∈ insert x E, same i a b := by
  obtain ⟨c, hc, he⟩ := hx
  have he' : same i c x := by
    fin_cases i <;> simp [same] at *
    · simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv he
    · exact he.symm
    · exact he.symm
  intro u hu v hv
  apply trans_same (y := c)
  · rcases Finset.mem_insert.mp hu with rfl | hu
    · exact he
    · exact h _ hu _ hc
  · rcases Finset.mem_insert.mp hv with rfl | hv
    · exact he'
    · exact h _ hc _ hv

private theorem origin {s t : Slat (G × G)} (h : s.core = t.core) :
    ∃ g, s.tag g = t :=
  ⟨s.head⁻¹ * t.head, by rw [← tag_tag]; change s.core.tag _ = _; rw [h, tag_core]⟩

variable {E F : Finset (G × G)} {x y g : G × G} {w : Slat (G × G)}

def Fits (E : Finset (G × G)) (x y g : G × G) (w : Slat (G × G)) : Prop :=
  y*g ∈ entries w ∧ ∀ u ∈ E, u ≠ x → u*g ∈ entries w

private theorem fits {t u : Slat (G × G)} (hs : s.Touches t) (hx : x ∉ entries t)
    (hy : y ≠ x) (hey : y ∈ entries s) (hE : E ⊆ entries s)
    (he : x ∈ E) (hw : w.Touches u) (hg : t.tag g = u) : Fits E x y g w := by
  obtain ⟨v, hv⟩ := missing hs
  have heq := (hv x (mem_entries.mp (hE he))).resolve_right (mt mem_entries.mpr hx)
  subst v
  have hh (z : G × G) (hz : z ∈ entries s) (hne : z ≠ x) : z*g ∈ entries w := by
    apply mem_entries.mpr
    apply vertex_up hw
    rw [← hg, tag]
    exact (vertex_map ..).mpr ⟨z, (hv z (mem_entries.mp hz)).resolve_left hne, rfl⟩
  exact ⟨hh y hey hy, fun z hz => hh z (hE hz)⟩

theorem outsider (hd : 4 ≤ d) (he : E.card = d+1) (hx : x ∈ E)
    (hn : ∀ b ∈ E, ¬ same i y b) (hw : w.len = d+1)
    (hF : F ⊆ entries w) (hf : d ≤ F.card) (h : ∀ a ∈ F, ∀ b ∈ F, same i a b)
    (hm : Fits E x y g w) : y*g ∉ F := by
  let T := (E.erase x).image (· * g)
  have hc : T.card = d := by
    rw [show T = _ from rfl, Finset.card_image_of_injective _ (fun _ _ => mul_right_cancel),
      Finset.card_erase_of_mem hx, he, Nat.add_sub_cancel]
  have hs : T ⊆ entries w := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    exact hm.2 u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1
  have hh := (Finset.card_le_card (Finset.union_subset hF hs)).trans (entries_le w)
  have hh' := Finset.card_union_add_card_inter F T
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (F ∩ T).card by omega)
  obtain ⟨hz', hz⟩ := Finset.mem_inter.mp hz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
  intro hy
  exact hn u (Finset.mem_of_mem_erase hu) (by
    simpa using same_mul (h _ hy _ hz') g⁻¹)

private theorem nocancel {t : Slat (G × G)} (hd : 4 ≤ d) (hl : s.len = d+1)
    (he : E.card = d+1) (hx : x ∈ E) (hs : entries s = insert y E) (hy : y ∉ E)
    (h : ∀ a ∈ E, ∀ b ∈ E, same i a b) (hn : ∀ b ∈ E, ¬ same i y b)
    (ht : s.bord t ≠ 0) (hxt : x ∉ entries t) : bd (one s) t.core ≠ 0 := by
  have hi : E ⊆ entries s := by rw [hs]; exact Finset.subset_insert ..
  have hey : y ∈ entries s := by rw [hs]; simp
  have hyx : y ≠ x := fun hy' => hy (hy' ▸ hx)
  rw [bd_one, ofIntegral_apply, Int.cast_ne_zero, delta, Finsupp.mapDomain_apply,
    Finsupp.sum, Finset.sum_eq_single_of_mem t (Finsupp.mem_support_iff.mpr ht),
    Finsupp.single_eq_same]
  · exact ht
  · intro u hu hne
    refine Finsupp.single_eq_of_ne ?_
    intro hcore
    obtain ⟨g, hg⟩ := origin hcore
    have hm := fits (touches_bord ht) hxt hyx hey hi hx
      (touches_bord (Finsupp.mem_support_iff.mp hu)) hg
    have ho := outsider hd he hx hn hl hi (by omega) h hm
    have hm' := hm.1
    rw [hs] at hm'
    have h1 := (Finset.mem_insert.mp hm').resolve_right ho
    have eg : g = 1 := mul_left_cancel (h1.trans (mul_one y).symm)
    rw [eg, tag_one] at hg
    exact hne hg.symm

private theorem off_inc {t : Slat (G × G)} (hd : 4 ≤ d)
    (he : E.card = d+1) (hx : x ∈ E) (hs : entries s = insert y E) (hy : y ∉ E)
    (h : ∀ a ∈ E, ∀ b ∈ E, same i a b) (hn : ∀ b ∈ E, ¬ same i y b)
    (ht : s.bord t ≠ 0) (hxt : x ∉ entries t) (j : Fin 3) :
    push (inc G j) z t.core = 0 := by
  by_contra hne
  have hm : t.core ∈ (z.mapDomain (Slat.map (inc G j))).support :=
    Finsupp.mem_support_iff.mpr hne
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
  have hc (p r : G × G) (hp : p ∈ entries t) (hr : r ∈ entries t) : same j p r := by
    have hh (v : G × G) (hv : v ∈ entries t) :
        v*t.head⁻¹ ∈ entries (u.map (inc G j)) := by
      rw [hu, core, tag, entries_map]
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    simpa using same_mul (on_inc j u (hh p hp) (hh r hr)) t.head
  obtain ⟨v, hv⟩ := missing (touches_bord ht)
  have heq := (hv x (mem_entries.mp (by rw [hs]; exact Finset.mem_insert_of_mem hx))).resolve_right
    (mt mem_entries.mpr hxt)
  subst v
  have he' : E.erase x ⊆ entries t := by
    intro b hb
    obtain ⟨hne', hb'⟩ := Finset.mem_erase.mp hb
    exact mem_entries.mpr ((hv b (mem_entries.mp (by rw [hs]; simp [hb']))).resolve_left hne')
  have hk : (E.erase x).card = d := by rw [Finset.card_erase_of_mem hx, he, Nat.add_sub_cancel]
  by_cases hij : i = j
  · subst j
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (E.erase x).card by omega)
    have hyt : y ∈ entries t := mem_entries.mpr ((hv y (mem_entries.mp (by rw [hs]; simp))).resolve_left
      (fun he' => hy (he' ▸ hx)))
    exact hn b (Finset.mem_of_mem_erase hb) (hc y b hyt (he' hb))
  · have hs' : (E.erase x).card ≤ 1 := Finset.card_le_one.mpr (fun p hp r hr =>
      meet hij (h _ (Finset.mem_of_mem_erase hp) _ (Finset.mem_of_mem_erase hr))
        (hc p r (he' hp) (he' hr)))
    omega

private theorem other (ha : s ∈ a.support) {t : Slat (G × G)}
    (h : bd (one s) t ≠ 0) (ht : bd a t = 0) :
    ∃ w ∈ a.support, w ≠ s ∧ bd (one w) t ≠ 0 := by
  by_contra! hno
  have ee := congrArg (fun c => bd c t) (expand a)
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at ee
  rw [ht, Finset.sum_eq_single_of_mem s ha (fun b hb hn => by rw [hno b hb hn, mul_zero])] at ee
  exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) h ee.symm

theorem needs_partner (hd : 4 ≤ d) (hl : s.len = d+1) (ha : s ∈ a.support)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (he : E.card = d+1) (hx : x ∈ E) (hs : entries s = insert y E) (hy : y ∉ E)
    (h : ∀ a ∈ E, ∀ b ∈ E, same i a b) (hn : ∀ b ∈ E, ¬ same i y b) :
    ∃ w ∈ a.support, w ≠ s ∧ large i d w ∧
      ∃ g, Fits E x y g w ∧ ∃ t, s.Touches t ∧ x ∉ entries t ∧ w.Touches (t.tag g) ∧
        bd (one s) t.core ≠ 0 ∧ bd (one w) t.core ≠ 0 := by
  have hi : E ⊆ entries s := by rw [hs]; exact Finset.subset_insert ..
  have hey : y ∈ entries s := by rw [hs]; simp
  have hyx : y ≠ x := fun hy' => hy (hy' ▸ hx)
  obtain ⟨t, ht, hxt⟩ := puncture (s := s)
    (by rw [hs, Finset.card_insert_of_notMem hy, he, hl]) (by omega) (hi hx)
  have hu := nocancel hd hl he hx hs hy h hn ht hxt
  have hv : bd a t.core = 0 := by
    change bd a = push (inc G 0) z - push (inc G 1) z - push (inc G 2) z at ea
    have ha' := off_inc (z := z) hd he hx hs hy h hn ht hxt
    rw [ea, Finsupp.sub_apply, Finsupp.sub_apply, ha' 0, ha' 1, ha' 2, sub_zero, sub_zero]
  obtain ⟨w, hw, hne, hb⟩ := other ha hu hv
  have hb₀ := hb
  rw [bd_one, ofIntegral_apply, Int.cast_ne_zero] at hb
  obtain ⟨v, hv', hcore⟩ := of_delta hb
  obtain ⟨g, hg⟩ := origin hcore.symm
  have hm := fits (touches_bord ht) hxt hyx hey hi hx (touches_bord hv') hg
  refine ⟨w, hw, hne, face_up (touches_bord hv') ?_, g, hm, t, touches_bord ht, hxt,
    by rw [hg]; exact touches_bord hv', hu, hb₀⟩
  rw [hcore]
  exact face_down (touches_bord ht) ⟨E, hi, he.ge, h⟩

private theorem too_many (hd : 4 ≤ d) (he : E.card = d+1)
    (h : ∀ a ∈ E, ∀ b ∈ E, same i a b) (hn : ∀ b ∈ E, ¬ same i y b)
    (hw : w.len = d+1) (hl : large i d w) (hh : ¬ large i (d+1) w)
    (hm : ∀ x ∈ E, ∃ g, Fits E x y g w) : False := by
  obtain ⟨F, hF, hf, h'⟩ := hl
  choose! f hf' using hm
  let T := entries w \ F
  have hc : E.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun x => y * f x) ?_ ?_
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨(hf' x hx).1, outsider hd he hx hn hw hF hf h' (hf' x hx)⟩
    · intro x hx x' hx' eq
      have e : f x = f x' := mul_left_cancel eq
      by_contra hn'
      apply hh
      refine ⟨E.image (· * f x), ?_, ?_, ?_⟩
      · intro t ht
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
        by_cases he' : u = x
        · rw [e]
          exact (hf' x' hx').2 u hu (he'.symm ▸ hn')
        exact (hf' x hx).2 u hu he'
      · rw [Finset.card_image_of_injective _ (fun _ _ => mul_right_cancel), he]
      · intro u hu v hv
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
        exact same_mul (h b hb c hc) _
  unfold T at hc
  rw [Finset.card_sdiff_of_subset hF] at hc
  have := entries_le w
  omega

def layer (a : Chain (G × G)) (q : ℕ) (i : Fin 3) :=
  a.support.filter (large i (q+2))

theorem light {m : ℕ} (ha : a ∈ Graded (G × G) (2*q+1))
    (hc : a.support.card < 3*(m+1)) : ∃ i, (layer a q i).card ≤ m := by
  by_contra! h
  have hd : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (layer a q) := by
    intro i _ j _ hne
    refine Finset.disjoint_left.mpr ?_
    intro s hs ht
    obtain ⟨hsa, hs'⟩ := Finset.mem_filter.mp hs
    exact hne (unique_direction ((Finsupp.mem_supported _ _).mp ha hsa).1 hs'
      (Finset.mem_filter.mp ht).2)
  have he : Finset.univ.biUnion (layer a q) ⊆ a.support := by
    intro s hs
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_filter.mp hi).1
  have hu := Finset.card_le_card he
  rw [Finset.card_biUnion hd] at hu
  have hk := (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    show m + 1 ≤ (layer a q i).card from h i)).trans hu
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hk
  omega

private theorem lone (hq : 2 ≤ q) (hc : (layer a q i).card ≤ q)
    (hn : ¬ Gap (2*q) a) (hs : s ∈ a.support) (hl : large i (2*q+1) s) :
    ∃ w ∈ a.support, large i (2*q) w ∧ ¬ large i (2*q+1) w ∧
      ∀ t ∈ a.support, t ≠ s → large i (2*q) t → t = w := by
  unfold Gap at hn
  push Not at hn
  have hx (n : Fin q) : ∃ t : ↥(layer a q i),
      large i (q+2+n.val) t.val ∧ ¬ large i (q+2+n.val+1) t.val := by
    obtain ⟨u, hu, hu', hn'⟩ := hn i (q+2+n.val) (by omega) (by omega)
    exact ⟨⟨u, Finset.mem_filter.mpr ⟨hu, smaller hu' (by omega)⟩⟩, hu', hn'⟩
  choose f hf using hx
  have hlt {x y : Fin q} (heq : f x = f y) : y.val ≤ x.val := by
    by_contra! hy
    have hu := (hf y).1
    rw [← heq] at hu
    exact (hf x).2 (smaller hu (by omega))
  have hi : Function.Injective f :=
    fun _ _ heq => Fin.ext (le_antisymm (hlt heq.symm) (hlt heq))
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, le_antisymm (Fintype.card_le_of_injective f hi)
      (by rw [Fintype.card_coe, Fintype.card_fin]; exact hc)⟩
  let m : Fin q := ⟨q-2, by omega⟩
  have hm : q+2+m.val = 2*q := by unfold m; simp; omega
  have hmf := hf m
  rw [hm] at hmf
  refine ⟨_, (Finset.mem_filter.mp (f m).property).1, hmf.1, hmf.2, ?_⟩
  intro t ht hne ht'
  obtain ⟨u, hu⟩ := bij.2 ⟨t, Finset.mem_filter.mpr ⟨ht, smaller ht' (by omega)⟩⟩
  obtain ⟨v, hv⟩ := bij.2 ⟨s, Finset.mem_filter.mpr ⟨hs, smaller hl (by omega)⟩⟩
  have hu' : t = (f u).val := (congrArg Subtype.val hu).symm
  have hv' : s = (f v).val := (congrArg Subtype.val hv).symm
  have ku : 2*q ≤ q+2+u.val := le_of_not_gt (fun h => (hf u).2 (smaller (hu' ▸ ht') h))
  have kv : 2*q+1 ≤ q+2+v.val := le_of_not_gt (fun h => (hf v).2 (smaller (hv' ▸ hl) h))
  have huv : u.val ≠ v.val := fun e => hne (hu'.trans ((congrArg (fun n => (f n).val)
    (Fin.ext e)).trans hv'.symm))
  rw [hu', show u = m from Fin.ext (by omega)]

private theorem pure (hq : 2 ≤ q) (hc : (layer a q i).card ≤ q)
    (hn : ¬ Gap (2*q) a) (ha : a ∈ Graded (G × G) (2*q+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hs : s ∈ a.support) (hl : large i (2*q+1) s) :
    ∀ x ∈ entries s, ∀ y ∈ entries s, same i x y := by
  obtain ⟨w, hw, hwd, hwn, hw'⟩ := lone hq hc hn hs hl
  obtain ⟨E, hE, hke, he⟩ := hl
  by_cases h : entries s ⊆ E
  · exact fun _ hx _ hy => he _ (h hx) _ (h hy)
  obtain ⟨y, hy, hy'⟩ := Finset.not_subset.mp h
  have hslen : s.len = 2*q+1 := ((Finsupp.mem_supported _ _).mp ha hs).1
  have hwlen : w.len = 2*q+1 := ((Finsupp.mem_supported _ _).mp ha hw).1
  have hf := entries_le s
  have hsu : insert y E ⊆ entries s := Finset.insert_subset hy hE
  have hcard := Finset.card_le_card hsu
  rw [Finset.card_insert_of_notMem hy'] at hcard
  have eq : entries s = insert y E := (Finset.eq_of_subset_of_card_le hsu (by
    rw [Finset.card_insert_of_notMem hy']; omega)).symm
  by_cases hye : ∃ b ∈ E, same i y b
  · rw [eq]
    exact coset _ _ _ he hye
  push Not at hye
  have ec : E.card = 2*q+1 := by omega
  apply False.elim
  apply too_many (by omega) ec he hye hwlen hwd hwn
  intro x hx
  obtain ⟨v, hv, hne, hv', hm⟩ := needs_partner (by omega) hslen hs ea ec hx eq hy' he hye
  rw [hw' v hv hne hv'] at hm
  obtain ⟨g, hg, _⟩ := hm
  exact ⟨g, hg⟩

private theorem high_faces (a : Chain (G × G)) (i : Fin 3) (d : ℕ) :
    (bd (a.filter (large i (d+1)))).filter (large i (d+1)) =
      (bd a).filter (large i (d+1)) := by
  let P := large (G := G) i (d+1)
  let b := a.filter P
  let c := a.filter (fun t => ¬ P t)
  have he : b + c = a := Finsupp.filter_add_filter_not a P
  have hc : (bd c).filter P = 0 := by
    refine (Finsupp.filter_eq_zero_iff _ _).mpr ?_
    intro t ht
    by_contra hn
    obtain ⟨s, hs, u, hu, rfl⟩ := face_of_boundary hn
    unfold c at hs
    rw [Finsupp.support_filter] at hs
    exact (Finset.mem_filter.mp hs).2 (face_up hu ht)
  change (bd b).filter P = (bd a).filter P
  rw [← he, map_add, Finsupp.filter_add, hc, add_zero]

private theorem take_high (i : Fin 3) (hd : 1 ≤ d)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z) :
    push (proj G i) ((bd a).filter (large i (d+1))) =
      if i = 0 then z.filter (Diagonal.count (d+1))
      else -(z.filter (Diagonal.count (d+1))) := by
  have aux (j : Fin 3) : (push (inc G j) z).filter (large i (d+1)) =
      if i = j then push (inc G j) (z.filter (Diagonal.count (d+1))) else 0 := by
    have hh := cut_inc (fun _ => True) i j (show 2 ≤ d+1 by omega) z
    rwa [(Finsupp.filter_eq_self_iff (fun _ => True) _).mpr (fun _ _ => trivial),
      (Finsupp.filter_eq_self_iff (fun _ => True) _).mpr (fun _ _ => trivial)] at hh
  change bd a = push (inc G 0) z - push (inc G 1) z - push (inc G 2) z at ea
  rw [ea, Finsupp.filter_sub, Finsupp.filter_sub, aux 0, aux 1, aux 2]
  fin_cases i <;> simp [push_push, retract, push_id]

private theorem small_faces {b : Chain (G × G)}
    (hp : ∀ s ∈ b.support, ∀ x ∈ entries s, ∀ y ∈ entries s, same i x y) :
    ∀ t ∈ (push (proj G i) ((bd b).filter (fun u => ¬large i (d+1) u))).support,
      (entries t).card ≤ d := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := Slat.map (proj G i)) (s := (bd b).filter (fun u => ¬large i (d+1) u)) ht)
  rw [Finsupp.support_filter] at hu
  obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hu
  obtain ⟨s, hs, v, hv, rfl⟩ := face_of_boundary (Finsupp.mem_support_iff.mp hb)
  rw [entries_map]
  apply Finset.card_image_le.trans
  rw [core, tag, entries_map, Finset.card_image_of_injective _ (fun _ _ => mul_right_cancel)]
  by_contra! h
  apply hn
  apply translate (s := v) (a := v.head⁻¹)
  exact ⟨entries v, Finset.Subset.refl _, h, fun _ hx _ hy => hp _ hs _
    (mem_entries.mpr (vertex_up hv (mem_entries.mp hx))) _
    (mem_entries.mpr (vertex_up hv (mem_entries.mp hy)))⟩

theorem fill_pure (hd : 1 ≤ d) (hz : z ∈ Cycle G d)
    (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hp : ∀ s ∈ a.support, large i (d+1) s →
      ∀ x ∈ entries s, ∀ y ∈ entries s, same i x y) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧ v.support.card ≤ a.support.card +
      (z.support.card + a.support.card * (d+2)) * Degenerate.price d := by
  let b := a.filter (large i (d+1))
  have hs : b.support ⊆ a.support := by
    unfold b
    rw [Finsupp.support_filter]
    exact Finset.filter_subset _ _
  have hb : b ∈ Graded (G × G) (d+1) := (Finsupp.mem_supported _ _).mpr
    (fun _ hx => (Finsupp.mem_supported _ _).mp ha (hs hx))
  let p := proj G i
  let w := push p b
  let v := if i = 0 then w else -w
  have hw : w ∈ Graded G (d+1) := push_graded _ hb
  have cw : w.support.card ≤ a.support.card :=
    (Cone.map_bound (Slat.map p) b).trans (Finset.card_le_card hs)
  have hv : v ∈ Graded G (d+1) ∧ v.support.card ≤ a.support.card := by
    unfold v
    split
    · exact ⟨hw, cw⟩
    · exact ⟨(Graded G _).neg_mem hw, by rwa [Finsupp.support_neg]⟩
  let u := z - bd v
  have hu : u ∈ Cycle G d := by
    refine ⟨(Graded G _).sub_mem hz.1 (bd_graded hv.1), ?_⟩
    change bd (z - bd v) = 0
    rw [map_sub, hz.2, bd_bd, sub_zero]
  have cu : u.support.card ≤ z.support.card + a.support.card * (d+2) := by
    refine (Cone.sub_bound z (bd v)).trans (Nat.add_le_add (le_refl _) ?_)
    rw [bd_eq]
    exact (Cone.map_bound core _).trans ((Cone.raw_bound (graded_le hv.1)).trans
      (Nat.mul_le_mul_right _ hv.2))
  let r := push p ((bd b).filter (fun t => ¬large i (d+1) t))
  have hr : ∀ t ∈ r.support, (entries t).card ≤ d := by
    refine small_faces ?_
    intro s h
    unfold b at h
    rw [Finsupp.support_filter] at h
    exact hp s (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
  have he : bd w = (if i = 0 then z.filter (Diagonal.count (d+1))
      else -(z.filter (Diagonal.count (d+1)))) + r := by
    have e := congrArg (push p) (Finsupp.filter_add_filter_not (bd b) (large i (d+1)))
    rw [map_add, show (bd b).filter (large i (d+1)) = _ from high_faces a i d,
      show push p ((bd a).filter (large i (d+1))) = _ from take_high i hd ea] at e
    exact (bd_push p b).trans e.symm
  have rep (t : Slat G) (ht : t ∈ u.support) : (entries t).card ≤ d := by
    by_contra! h
    have hrt : r t = 0 := by
      by_contra hne
      exact h.not_ge (hr _ (Finsupp.mem_support_iff.mpr hne))
    have hcount : Diagonal.count (d+1) t := h
    apply Finsupp.mem_support_iff.mp ht
    unfold u v
    split <;> rename_i h0 <;>
      simp only [map_neg, he, h0, ite_true, ite_false, Finsupp.neg_apply, Finsupp.sub_apply,
        Finsupp.add_apply, Finsupp.filter_apply_pos _ _ hcount, hrt, add_zero, neg_neg, sub_self]
  obtain ⟨v', hv', ev', cv'⟩ := Degenerate.fill hu rep
  refine ⟨v'+v, (Graded G _).add_mem hv' hv.1, ?_, ?_⟩
  · rw [map_add, ev', show u = z - bd v from rfl, sub_add_cancel]
  · rw [add_comm]
    exact (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hv.2 (cv'.trans (Nat.mul_le_mul_right _ cu))))

/-- In even degree `2*q ≥ 4`, fewer than `3*(q+1)` diagonal witness
terms suffice over every group. The high cut can leave additional terms
with repeated vertices, accounted for by the extra boundary cost. -/
theorem fill (hq : 2 ≤ q) (hz : z ∈ Cycle G (2*q)) (ha : a ∈ Graded (G × G) (2*q+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : a.support.card < 3*(q+1)) :
    ∃ v ∈ Graded G (2*q+1), bd v = z ∧ v.support.card ≤ a.support.card +
      (z.support.card + a.support.card * (2*q+2)) * Degenerate.price (2*q) := by
  by_cases hg : Gap (2*q) a
  · obtain ⟨v, hv, he, hk⟩ := fill_of_gap hz ha ea hg
    exact ⟨v, hv, he, hk.trans (Nat.add_le_add (le_refl _)
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))⟩
  obtain ⟨i, hi⟩ := light ha hc
  exact fill_pure (by omega) hz ha ea (fun _ hs hl => pure hq hi hg ha ea hs hl)

#print axioms coset
#print axioms outsider
#print axioms needs_partner
#print axioms light
#print axioms fill_pure
#print axioms fill

end SixPoint.Sharp
