module

public import BeilinsonSoule.BarCopies
public import BeilinsonSoule.BarOne

/-! Reconstruction of all sheets and their face matchings. -/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Bar.Moore

open Finset Classical Matching

variable {G : Type*} [Group G] {n l : ℕ}

def labels (n : ℕ) := List.ofFn (id : Fin n → Fin n)

@[simp] theorem label_length (n : ℕ) : (labels n).length = n := by simp [labels]

theorem label_nodup (n : ℕ) : (labels n).Nodup := by
  rw [labels, List.nodup_ofFn]
  exact Function.injective_id

theorem survives {i j : Fin n} (ne : i ≠ j) : j ∈ (labels n).eraseIdx i.val := by
  have l : ((labels n).eraseIdx i.val).length = n-1 := by
    rw [List.length_eraseIdx, label_length, ite_eq_left i.isLt]
  by_cases lt : j.val < i.val
  · have e : j.val < ((labels n).eraseIdx i.val).length := by omega
    refine List.mem_iff_get.mpr ⟨⟨j.val,e⟩,?_⟩
    rw [List.get_eq_getElem, List.getElem_eraseIdx]
    simp [labels, lt]
  · have g : i.val < j.val := by omega
    have e : j.val-1 < ((labels n).eraseIdx i.val).length := by omega
    refine List.mem_iff_get.mpr ⟨⟨j.val-1,e⟩,?_⟩
    have hn : ¬ j.val-1 < i.val := by omega
    rw [List.get_eq_getElem, List.getElem_eraseIdx]
    simp [labels,hn,show j.val-1+1 = j.val by omega]

theorem translate_of_canon {p q : List G} (eq : canon p = canon q) :
    ∃ g : G, p.map (g * ·) = q := by
  cases p with
  | nil =>
    cases q with
    | nil => exact ⟨1,rfl⟩
    | cons y q => simp [canon] at eq
  | cons x p =>
    cases q with
    | nil => simp [canon] at eq
    | cons y q =>
      refine ⟨y*x⁻¹,?_⟩
      have e := congrArg (List.map (y * ·)) eq
      simp only [canon, List.map_map, Function.comp_def, mul_inv_cancel_left] at e
      simpa [mul_assoc, Function.comp_def] using e

def rows (p : Fin l → List G) (hp : ∀ i, (p i).length = n)
    (j : Fin n) (i : Fin l) := (p i).get (Fin.cast (hp i).symm j)

omit [Group G] in
theorem rows_eq (p : Fin l → List G) (hp : ∀ i, (p i).length = n) (i : Fin l) :
    (labels n).map (fun j => rows p hp j i) = p i := by
  rw [labels, List.map_ofFn]
  have e : ∀ (w : List G) (h : w.length = n),
      List.ofFn (fun j : Fin n => w.get (Fin.cast h.symm j)) = w := by
    intro w h
    subst n
    exact List.ofFn_get _
  exact e (p i) (hp i)

theorem one_match (p q : Fin l → List G) (hp : ∀ i, (p i).length = n)
    (hq : ∀ i, (q i).length = n) (i : Fin n) (a b' : Fin l)
    (eq : canon ((p a).eraseIdx i.val) = canon ((q b').eraseIdx i.val)) :
    ∃ g : G, ∀ j, i ≠ j → g * rows p hp j a = rows q hq j b' := by
  obtain ⟨g,e⟩ := translate_of_canon eq
  rw [← rows_eq p hp a, ← rows_eq q hq b', List.eraseIdx_map, List.eraseIdx_map,
      List.map_map] at e
  exact ⟨g,fun _ ne => List.map_eq_map_iff.mp e _ (survives ne)⟩

def same (p : Fin l → List G) (i : Fin n) (j : Fin l) :=
  canon ((p j).eraseIdx i.val)

theorem transition (p q : Fin l → List G) (hp : ∀ i, (p i).length = n)
    (hq : ∀ i, (q i).length = n) (i : Fin n)
    (eq : (∑ j, b (same p i j)) = ∑ j, b (same q i j)) :
    ∃ a : Wreath (Fin l) G, ∀ j, i ≠ j → ∀ v,
       a.shift v * rows p hp j (a.perm v) = rows q hq j v := by
  obtain ⟨e,he⟩ := match_faces _ _ eq
  choose g h using fun v => one_match p q hp hq i (e v) v (he v)
  exact ⟨⟨e,g⟩,fun j ne v => h v j ne⟩

theorem pair_input {z : Chain G} (len : Len (n+1) z)
    (bal : ∀ i < n+1, coin (dropAt i z) = 0) :
    ∃ (c l : ℕ) (A : Matching (Fin (n+1)) (Fin l) G), 0 < c ∧
        A.inp (labels (n+1)) = (c : ℚ) • z := by
  obtain ⟨c,l,k,p,q,hc,hp,hq,eq⟩ := signed len
  have e (i : Fin (n+1)) :
      (∑ j, b (same p i j)) = ∑ j, b (same q i j) := by
    have h : coin (dropAt i.val ((c : ℚ) • z)) = 0 := by
      rw [map_smul, map_smul, bal _ i.isLt, smul_zero]
    rw [eq, map_sub, map_sub, sub_eq_zero] at h
    simpa only [map_sum, drop_b, coin_b, same] using h
  obtain ⟨f,_⟩ := match_faces _ _ (e 0)
  have size := Fintype.card_congr f
  simp only [Fintype.card_fin] at size
  subst k
  choose a ha using fun i => transition p q hp hq i (e i)
  refine ⟨c,l,⟨rows p hp,rows q hq,a,ha⟩,hc,?_⟩
  rw [Matching.inp,eq,lists_eq,lists_eq]
  simp only [push_b, rows_eq]

end BeilinsonSoule.Bar.Moore
