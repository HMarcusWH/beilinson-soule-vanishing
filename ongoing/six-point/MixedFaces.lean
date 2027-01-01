import Diagonal

/-!
# Counting pure faces of mixed simplices

A mixed product simplex with at least four distinct vertices in some
right coset supplies at most one face in the reduced diagonal. If every
coset size occurs, one simplex cannot supply any such face. This yields
a strict support inequality before taking account of coefficients.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.SmallBudget WeightProof
open scoped Classical

namespace SixPoint.MixedFaces

/-- The vertices do not all lie in a single right coset of subgroup `i`. -/
def mixed {G : Type} [Group G] (i : Fin 3) (s : Slat (G × G)) : Prop :=
  ¬ ∀ x ∈ entries s, ∀ y ∈ entries s, same i x y

variable {X G : Type}

private theorem unique_omission {s t u : Slat X} (ht : s.Touches t) (hu : s.Touches u)
    {x : X} (hs : x ∈ entries s) (hxt : x ∉ entries t) (hxu : x ∉ entries u) : t = u := by
  induction ht generalizing u with
  | first v s =>
    have e := (Finset.mem_insert.mp hs).resolve_right hxt
    subst v
    cases hu with
    | first => rfl
    | second | later => simp [entries] at hxu
  | second v w =>
    simp [entries] at hs hxt
    have e := hs.resolve_left hxt
    subst w
    cases hu with
    | first => simp [entries] at hxu
    | second => rfl
    | later _ h => cases h
  | later v h ih =>
    simp only [entries, Finset.mem_insert, not_or] at hs hxt
    have hs' := hs.resolve_left hxt.1
    cases hu with
    | first => exact (hxu hs').elim
    | second => cases h
    | later _ h' =>
      exact congrArg (add v) (ih h' hs' hxt.2 (fun hx => hxu (Finset.mem_insert_of_mem hx)))

variable [Group G] {i j : Fin 3} {s t u : Slat (G × G)} {r : Slat G}
  {a : Chain (G × G)} {z : Chain G}

private theorem trans_same {x y w : G × G} (h : same i x y) (h' : same i y w) :
    same i x w := by
  fin_cases i <;> simp [same] at *
  · calc
      _ = x.1*y.1⁻¹*(y.1*w.1⁻¹) := by simp [← mul_assoc]
      _ = _ := by rw [h, h']; simp [← mul_assoc]
  · exact h.trans h'
  · exact h.trans h'

theorem pure_face (he : t.core = r.map (inc G i)) :
    ∀ x ∈ entries t, ∀ y ∈ entries t, same i x y := by
  intro x hx y hy
  have hc (v) (hv : v ∈ entries t) : v*t.head⁻¹ ∈ entries (r.map (inc G i)) := by
    rw [← he, core, tag, entries_map]
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
  simpa using same_mul (on_inc i r (hc x hx) (hc y hy)) t.head

theorem unique_face (hl : large i 3 s) (hm : mixed i s)
    (ht : s.Touches t) (hu : s.Touches u)
    (pt : ∀ x ∈ entries t, ∀ y ∈ entries t, same i x y)
    (pu : ∀ x ∈ entries u, ∀ y ∈ entries u, same i x y) : t = u := by
  by_contra hne
  obtain ⟨E, hE, hk, _⟩ := hl
  obtain ⟨p, hp⟩ := missing ht
  obtain ⟨q, hq⟩ := missing hu
  obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({p,q} : Finset (G × G)).card < E.card from
      lt_of_le_of_lt Finset.card_le_two (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
  have hvt : v ∈ entries t :=
    mem_entries.mpr ((hp v (mem_entries.mp (hE hv))).resolve_left hv'.1)
  have hvu : v ∈ entries u :=
    mem_entries.mpr ((hq v (mem_entries.mp (hE hv))).resolve_left hv'.2)
  have hy (x) (hx : x ∈ entries s) : same i x v ∧ same i v x := by
    by_cases hxt : x ∈ entries t
    · exact ⟨pt _ hxt _ hvt, pt _ hvt _ hxt⟩
    have hxu : x ∈ entries u := by
      by_contra hn
      exact hne (unique_omission ht hu hx hxt hn)
    exact ⟨pu _ hxu _ hvu, pu _ hvu _ hxu⟩
  exact hm (fun x hx y hy' => trans_same (hy x hx).1 (hy y hy').2)

private theorem on_constant (i j : Fin 3) (r : Slat G)
    (h : ∀ x, vertex r x → x = 1) : r.map (inc G i) = r.map (inc G j) := by
  induction r with
  | tip a => rw [Slat.map, Slat.map, h a rfl, map_one, map_one]
  | add a t ih => rw [Slat.map, Slat.map, h a (.inl rfl), map_one, map_one,
      ih (fun x hx => h x (.inr hx))]

theorem mapped (i : Fin 3) (hr : r ∈ z.support)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z) :
    bd a (r.map (inc G i)) ≠ 0 := by
  have hn := Finsupp.mem_support_iff.mp hr
  change bd a = push (inc G 0) z - push (inc G 1) z - push (inc G 2) z at ea
  have ex (j : Fin 3) : push (inc G j) z (r.map (inc G j)) = z r :=
    exact_entry _ (proj G j) (fun x => DFunLike.congr_fun (retract j) x) _ _
  rw [ea, Finsupp.sub_apply, Finsupp.sub_apply]
  by_cases hc : ∀ x, vertex r x → x = 1
  · have eq (j : Fin 3) : push (inc G j) z (r.map (inc G i)) = z r := by
      rw [on_constant i j r hc, ex]
    rwa [eq 0, eq 1, eq 2, sub_self, zero_sub, neg_ne_zero]
  push Not at hc
  obtain ⟨x, hx, hx'⟩ := hc
  have eq (j : Fin 3) : push (inc G j) z (r.map (inc G i)) =
      if i = j then z r else 0 := by
    split
    · subst j
      exact ex i
    · rename_i hne
      refine other_entry _ _ hx ?_ z
      intro y
      fin_cases i <;> fin_cases j <;> simp [inc, diag] at hne ⊢ <;> grind
  rw [eq 0, eq 1, eq 2]
  fin_cases i <;> simp [hn]

theorem direction (hl : large i 3 s) (ht : s.Touches t)
    (he : t.core = r.map (inc G j)) : i = j := by
  have hc := face_down (k := 2) ht hl
  rw [he] at hc
  exact ((large_inc i j (by decide : 2 ≤ 2) r).mp hc).1

theorem unique_copy {r' : Slat G} (hl : large i 3 s) (hm : mixed i s)
    (ht : s.Touches t) (hu : s.Touches u)
    (et : t.core = r.map (inc G i)) (eu : u.core = r'.map (inc G i)) : r = r' := by
  have e := unique_face hl hm ht hu (pure_face et) (pure_face eu)
  have he := et.symm.trans ((congrArg core e).trans eu)
  have h := congrArg (Slat.map (proj G i)) he
  have ep : (proj G i) ∘ (inc G i) = id := funext (fun x => DFunLike.congr_fun (retract i) x)
  rwa [map_map, map_map, ep, map_id, map_id] at h

/-- In the absence of a gap, some term realizes maximum coset size
three. Such a term cannot provide any of the three copies. -/
theorem strict_count
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hg : ¬ Gap 4 a) (hm : ∀ s ∈ a.support, ∃ i, large i 4 s ∧ mixed i s) :
    3 * z.support.card + 1 ≤ a.support.card := by
  unfold Gap at hg
  push Not at hg
  obtain ⟨w, hw, hw3, hw4⟩ := hg 0 3 (by decide) (by decide)
  have hits (p : Fin 3 × ↥z.support) : ∃ v : ↥(a.support.erase w), ∃ t,
      v.val.Touches t ∧ t.core = p.2.val.map (inc G p.1) := by
    obtain ⟨v, hv, t, ht, he⟩ := face_of_boundary (mapped p.1 p.2.property ea)
    have hne : v ≠ w := by
      intro h
      subst v
      obtain ⟨i, hi, _⟩ := hm w hw
      have ei := direction (smaller hi (by decide)) ht he
      have ej := direction hw3 ht he
      exact hw4 ((ei.trans ej.symm) ▸ hi)
    exact ⟨⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩⟩, t, ht, he⟩
  choose f t hf ef using hits
  have inj : Function.Injective f := by
    intro p q he
    obtain ⟨i, hi, hmi⟩ := hm (f p).val (Finset.mem_of_mem_erase (f p).property)
    have hq := hf q
    rw [← he] at hq
    have ep := direction (smaller hi (by decide)) (hf p) (ef p)
    have eq := direction (smaller hi (by decide)) hq (ef q)
    refine Prod.ext (ep.symm.trans eq) (Subtype.ext ?_)
    exact unique_copy (smaller hi (by decide)) hmi (hf p) hq (by rw [ep]; exact ef p) (by rw [eq]; exact ef q)
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe] at hc
  exact (Nat.succ_le_succ hc).trans (Finset.card_erase_add_one hw).le

/-- At most three target terms remain with twelve mixed witness terms
in degree four. -/
theorem short (_hz : z ∈ Cycle G 4) (_ha : a ∈ Graded (G × G) 5)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hg : ¬ Gap 4 a) (hm : ∀ s ∈ a.support, ∃ i, large i 4 s ∧ mixed i s)
    (hc : a.support.card ≤ 12) : z.support.card ≤ 3 := by
  have := strict_count ea hg hm
  omega

#print axioms pure_face
#print axioms unique_face
#print axioms mapped
#print axioms direction
#print axioms unique_copy
#print axioms strict_count
#print axioms short

end SixPoint.MixedFaces
