import Elimination

/-!
# Small witnessed inputs in positive even degree

The three images of a nonconstant simplex under the diagonal and the
two factor inclusions cannot all be deletion faces of one product
simplex, even after independent right translations of the faces.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Elimination
open scoped Classical

namespace SixPoint.SmallBudget

variable {X Y G H K : Type} {d : ℕ}

def vertex : Slat X → X → Prop
  | tip a, x => x = a
  | add a t, x => x = a ∨ vertex t x

theorem vertex_map (s : Slat X) (f : X → Y) (y : Y) :
    vertex (s.map f) y ↔ ∃ x, vertex s x ∧ f x = y := by
  induction s with
  | tip a => simp [Slat.map, vertex, eq_comm]
  | add a t ih => simp [Slat.map, vertex, ih, or_and_right, exists_or, eq_comm]

theorem vertex_head (s : Slat X) : vertex s s.head := by
  cases s <;> simp [vertex, head]

theorem vertex_up {s t : Slat X} (h : s.Touches t) {x : X} (hx : vertex t x) :
    vertex s x := by
  induction h with
  | first => exact .inr hx
  | second => exact .inl hx
  | later _ _ ih => exact Or.imp_right ih hx

theorem missing {s t : Slat X} (h : s.Touches t) :
    ∃ v, ∀ x, vertex s x → x = v ∨ vertex t x := by
  induction h with
  | first v s => exact ⟨v, fun _ hx => hx⟩
  | second v w => exact ⟨w, fun _ hx => Or.symm hx⟩
  | later v _ ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact .inr (.inl rfl)
    exact Or.imp_right Or.inr (hw x hx)

theorem constant_eq {s t : Slat X} {v : X} (hl : s.len = t.len)
    (hs : ∀ x, vertex s x → x = v) (ht : ∀ x, vertex t x → x = v) : s = t := by
  induction s generalizing t with
  | tip a =>
    cases t with
    | tip b => exact congrArg tip ((hs a rfl).trans (ht b rfl).symm)
    | add => simp [len] at hl
  | add a s ih =>
    cases t with
    | tip => simp [len] at hl
    | add b t =>
      exact congrArg₂ add ((hs a (.inl rfl)).trans (ht b (.inl rfl)).symm)
        (ih (Nat.succ.inj hl) (fun x hx => hs x (.inr hx)) (fun x hx => ht x (.inr hx)))

private def misses (P : X → Prop) : Slat X → ℕ
  | tip a => if P a then 0 else 1
  | add a s => (if P a then 0 else 1) + misses P s

private theorem no_miss {s : Slat X} {P : X → Prop} (hp : ∀ x, vertex s x → P x) :
    misses P s = 0 := by
  induction s with
  | tip a => rw [misses, ite_eq_left (hp a rfl)]
  | add a s ih =>
    rw [misses, ite_eq_left (hp a (.inl rfl)), ih (fun x hx => hp x (.inr hx)), zero_add]

private theorem miss_le (P : X → Prop) {s t : Slat X} (h : s.Touches t) :
    misses P s ≤ misses P t + 1 := by
  induction h with
  | first => rw [misses]; split <;> omega
  | second => rw [misses, misses, misses]; split_ifs <;> omega
  | later _ _ ih => rw [misses, misses]; omega

private theorem at_most_one {P : X → Prop} {s t : Slat X} (h : s.Touches t)
    (hp : ∀ x, vertex t x → P x) : misses P s ≤ 1 := by
  have he := miss_le P h
  rwa [no_miss hp, Nat.zero_add] at he

private theorem all_miss (P Q R : X → Prop) (h : ∀ x, P x → Q x → R x → False) (s : Slat X) :
    s.len + 1 ≤ misses P s + misses Q s + misses R s := by
  induction s with
  | tip a =>
    have := h a
    simp only [misses, len]
    split_ifs <;> first | omega | exact False.elim (this ‹_› ‹_› ‹_›)
  | add a s ih =>
    have := h a
    simp only [misses, len]
    split_ifs <;> first | omega | exact False.elim (this ‹_› ‹_› ‹_›)

variable [Group G]

theorem on_face {s : Slat G} {t : Slat (G × G)} {f : G →* G × G}
    (h : t.core = s.map f) (y : G × G) :
    vertex t y ↔ ∃ x, vertex s x ∧ f x * t.head = y := by
  have he : t = s.map (fun x => f x * t.head) := by
    calc
      _ = t.core.tag t.head := (tag_core t).symm
      _ = (s.map f).tag t.head := by rw [h]
      _ = _ := map_map ..
  exact (congrArg (fun u => vertex u y) he).to_iff.trans (vertex_map ..)

private theorem varies {s : Slat G} (h1 : s.head = 1) (hn : ∃ g, vertex s g ∧ g ≠ 1)
    (a b : G) : ∃ g, vertex s g ∧ g * a ≠ b := by
  obtain ⟨g, hg, hg'⟩ := hn
  by_cases he : g * a = b
  · have h : vertex s 1 := h1 ▸ vertex_head s
    exact ⟨1, h, fun h' => hg' (mul_right_cancel (he.trans h'.symm))⟩
  exact ⟨g, hg, he⟩

theorem three_faces {s : Slat G} (h1 : s.head = 1) (hn : ∃ g, vertex s g ∧ g ≠ 1)
    {u l r t : Slat (G × G)} (hu : 3 ≤ u.len)
    (hl : u.Touches l) (hr : u.Touches r) (ht : u.Touches t)
    (el : l.core = s.map (MonoidHom.inl G G)) (er : r.core = s.map (MonoidHom.inr G G))
    (et : t.core = s.map (diag G)) : False := by
  let a := r.head.1
  let b := l.head.2
  let c := t.head.1⁻¹ * t.head.2
  let P := fun x : G × G => x.1 = a
  let Q := fun x : G × G => x.2 = b
  let R := fun x : G × G => x.1 * c = x.2
  have hp (x : G × G) (hx : vertex r x) : P x := by
    obtain ⟨g, _, rfl⟩ := (on_face er x).mp hx
    exact one_mul a
  have hq (x : G × G) (hx : vertex l x) : Q x := by
    obtain ⟨g, _, rfl⟩ := (on_face el x).mp hx
    exact one_mul b
  have hd (x : G × G) (hx : vertex t x) : R x := by
    obtain ⟨g, _, rfl⟩ := (on_face et x).mp hx
    change g * t.head.1 * (t.head.1⁻¹ * t.head.2) = g * t.head.2
    rw [← mul_assoc, mul_inv_cancel_right]
  have e : a * c = b := by
    by_contra he
    have hc := all_miss P Q R (fun x ha hb hx =>
      he (by rw [← ha, ← hb]; exact hx)) u
    have hP := at_most_one hr hp
    have hQ := at_most_one hl hq
    have hR := at_most_one ht hd
    omega
  obtain ⟨g, hg, ng⟩ := varies h1 hn l.head.1 a
  obtain ⟨k, hk, nk⟩ := varies h1 hn r.head.2 b
  let x := (MonoidHom.inl G G g) * l.head
  let y := (MonoidHom.inr G G k) * r.head
  have hx : vertex l x := (on_face el x).mpr ⟨g, hg, rfl⟩
  have hy : vertex r y := (on_face er y).mpr ⟨k, hk, rfl⟩
  have nq : ¬ R x := fun h => ng (mul_right_cancel ((h.trans (hq x hx)).trans e.symm))
  have np : ¬ R y := fun h => nk (h.symm.trans ((congrArg (· * c) (hp y hy)).trans e))
  obtain ⟨v, hv⟩ := missing ht
  have ex := (hv x (vertex_up hl hx)).resolve_right (fun h => nq (hd _ h))
  have ey := (hv y (vertex_up hr hy)).resolve_right (fun h => np (hd _ h))
  exact ng ((congrArg Prod.fst (ex.trans ey.symm)).trans (hp y hy))

theorem exact_entry (f : G →* G × G) (r : G × G → G)
    (h : ∀ x, r (f x) = x) (z : Chain G) (s : Slat G) : push f z (s.map f) = z s := by
  apply Finsupp.mapDomain_apply_of_injective
  have he (t : Slat G) : (t.map f).map r = t := by
    rw [map_map, show r ∘ f = id from funext h, map_id]
  exact Function.LeftInverse.injective (g := Slat.map r) he

theorem other_entry (f g : G →* G × G) {s : Slat G} {x : G} (hx : vertex s x)
    (h : ∀ y, g y ≠ f x) (z : Chain G) : push g z (s.map f) = 0 := by
  by_contra hn
  have he : s.map f ∈ (z.mapDomain (Slat.map g)).support :=
    Finsupp.mem_support_iff.mpr hn
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support he)
  have hv := (vertex_map s f (f x)).mpr ⟨x, hx, rfl⟩
  rw [← ht] at hv
  obtain ⟨y, _, hy⟩ := (vertex_map t g (f x)).mp hv
  exact h y hy

theorem face_of_boundary {a : Chain G} {t : Slat G} (h : bd a t ≠ 0) :
    ∃ u ∈ a.support, ∃ l, u.Touches l ∧ l.core = t := by
  have ht := Finsupp.mem_support_iff.mpr h
  rw [expand a, map_sum] at ht
  obtain ⟨u, hu, he⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
  rw [map_smul, bd_one] at he
  have h' := Finsupp.mem_support_iff.mp (Finsupp.support_smul he)
  rw [ofIntegral_apply, Int.cast_ne_zero] at h'
  obtain ⟨l, hl, hl'⟩ := of_delta h'
  exact ⟨u, hu, l, touches_bord hl, hl'⟩

/-- A nonconstant term in the cycle forces at least two distinct terms in
the primitivity witness. This also applies in odd degrees starting at three. -/
theorem witness_support {z : Chain G} {a : Chain (G × G)} (hd : 2 ≤ d)
    (hz : z ∈ Graded G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    {s : Slat G} (hs : s ∈ z.support) (hn : ∃ t, vertex s t ∧ t ≠ 1) :
    2 ≤ a.support.card := by
  by_contra! h
  have uniq := Finset.card_le_one.mp (show a.support.card ≤ 1 by omega)
  have h1 : s.head = 1 := ((Finsupp.mem_supported _ _).mp hz hs).2
  have hs' := Finsupp.mem_support_iff.mp hs
  obtain ⟨x, hx, nx⟩ := hn
  let L := MonoidHom.inl G G
  let R := MonoidHom.inr G G
  let D := diag G
  have hL : bd a (s.map L) ≠ 0 := by
    rw [ea, Finsupp.sub_apply, Finsupp.sub_apply,
      exact_entry L Prod.fst (fun _ => rfl),
      other_entry L D hx (by intro y; simp [L, D, diag]; grind) z,
      other_entry L R hx (by intro y; simp [L, R, Ne.symm nx]) z]
    simpa only [zero_sub, sub_zero, neg_ne_zero] using hs'
  have hR : bd a (s.map R) ≠ 0 := by
    rw [ea, Finsupp.sub_apply, Finsupp.sub_apply,
      exact_entry R Prod.snd (fun _ => rfl),
      other_entry R D hx (by intro y; simp [R, D, diag]; grind) z,
      other_entry R L hx (by intro y; simp [L, R, Ne.symm nx]) z]
    simpa only [zero_sub, sub_zero, neg_ne_zero] using hs'
  have hD : bd a (s.map D) ≠ 0 := by
    rw [ea, Finsupp.sub_apply, Finsupp.sub_apply,
      exact_entry D Prod.fst (fun _ => rfl),
      other_entry D L hx (by intro y; simp [L, D, diag, Ne.symm nx]) z,
      other_entry D R hx (by intro y; simp [R, D, diag, Ne.symm nx]) z]
    simpa only [sub_zero] using hs'
  obtain ⟨u, hu, l, hl, el⟩ := face_of_boundary hL
  obtain ⟨v, hv, r, hr, er⟩ := face_of_boundary hR
  obtain ⟨w, hw, t, ht, et⟩ := face_of_boundary hD
  have he : u.len = d + 1 := ((Finsupp.mem_supported _ _).mp ha hu).1
  rw [uniq _ hv _ hu] at hr
  rw [uniq _ hw _ hu] at ht
  exact three_faces h1 ⟨x, hx, nx⟩ (by rw [he]; omega) hl hr ht el er et

omit [Group G] in
private theorem face_total (s : Slat G) :
    Finsupp.linearCombination ℤ (fun _ => (1 : ℤ)) s.bord =
      if 0 < s.len ∧ s.len % 2 = 0 then 1 else 0 := by
  induction s with
  | tip => simp [bord, len]
  | add v s ih =>
    rw [bord, map_sub, map_sub, Finsupp.linearCombination_single,
      Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_single,
      show (fun _ : Slat G => (1 : ℤ)) ∘ add v = (fun _ => 1) from rfl, ih, aug_eq, len]
    simp only [smul_eq_mul, mul_one]
    split_ifs <;> omega

theorem nonzero_face {s : Slat G} (hp : 0 < s.len) (he : Even s.len) :
    bd (one s) ≠ 0 := by
  intro h
  have hd : s.delta = 0 := by
    ext t
    have e := DFunLike.congr_fun h t
    rwa [bd_one, ofIntegral_apply, Finsupp.zero_apply, Int.cast_eq_zero] at e
  have H := congrArg (Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))) hd
  rw [delta, Finsupp.linearCombination_mapDomain, map_zero,
    show (fun _ : Slat G => (1 : ℤ)) ∘ core = (fun _ => 1) from rfl,
    face_total, ite_eq_left ⟨hp, Nat.even_iff.mp he⟩] at H
  exact one_ne_zero H

/-- A positive even-dimensional simplex cannot itself be a cycle, since
its signed face coefficients sum to one. -/
theorem cycle_support {z : Chain G} (hd : 0 < d) (he : Even d)
    (hz : z ∈ Graded G d) (ec : bd z = 0) (hn : z ≠ 0) : 2 ≤ z.support.card := by
  have h := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hn)
  by_contra! hsmall
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (show z.support.card = 1 by omega)
  have hi : s ∈ z.support := hs.symm ▸ Finset.mem_singleton_self s
  have hl : s.len = d := ((Finsupp.mem_supported _ _).mp hz hi).1
  have en : bd (one s) ≠ 0 := nonzero_face (hl.symm ▸ hd) (hl.symm ▸ he)
  rw [expand z, hs, Finset.sum_singleton, map_smul] at ec
  exact en ((smul_eq_zero.mp ec).resolve_left (Finsupp.mem_support_iff.mp hi))

/-- The nonzero cycle and its diagonal witness each use at least two terms. -/
theorem support_pair {z : Chain G} {a : Chain (G × G)} (hd : 2 ≤ d) (he : Even d)
    (hz : z ∈ Graded G d) (ha : a ∈ Graded (G × G) (d+1)) (ec : bd z = 0)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hn : z ≠ 0) : 2 ≤ z.support.card ∧ 2 ≤ a.support.card := by
  have h2 := cycle_support (by omega) he hz ec hn
  have hex : ∃ s ∈ z.support, ∃ t, vertex s t ∧ t ≠ 1 := by
    by_contra! h
    have h1 : z.support.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro s hs t ht
      have ls : s.len = d := ((Finsupp.mem_supported _ _).mp hz hs).1
      have lt : t.len = d := ((Finsupp.mem_supported _ _).mp hz ht).1
      exact constant_eq (ls.trans lt.symm) (h s hs) (h t ht)
    omega
  obtain ⟨s, hs, hs'⟩ := hex
  exact ⟨h2, witness_support hd hz ha ea hs hs'⟩

/-- The cycle and primitivity witness alone cost at least four terms
for every nonzero input in positive even degree. -/
theorem lower_bound {z : Chain G} {a : Chain (G × G)} (hd : 2 ≤ d) (he : Even d)
    (hz : z ∈ Graded G d) (ha : a ∈ Graded (G × G) (d+1)) (ec : bd z = 0)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hn : z ≠ 0) : 4 ≤ z.support.card + a.support.card := by
  exact Nat.add_le_add (support_pair hd he hz ha ec ea hn).1 (support_pair hd he hz ha ec ea hn).2

variable [Group H] [Group K]

/-- At input support three or smaller the target is identically zero.
There is no restriction on the exterior coefficient, including zero. -/
theorem zero {L J : G →* H} {c : ℤ} {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (hd : 2 ≤ d) (he : Even d) (h : Witness d L J c z a b)
    (hs : z.support.card + a.support.card + b.support.card ≤ 3) : z = 0 := by
  obtain ⟨hz, ha, _, ec, ea, _⟩ := h
  by_contra hn
  have := lower_bound hd he hz ha ec ea hn
  omega

theorem filled {L J : G →* H} {c : ℤ} {z : Chain G} {a : Chain (G × G)} {b : Chain H}
    (target : G →* K) (hd : 2 ≤ d) (he : Even d) (h : Witness d L J c z a b)
    (hs : z.support.card + a.support.card + b.support.card ≤ 3) :
    Filled d 0 (push target z) := by
  rw [zero hd he h hs, map_zero]
  exact ⟨0, (Graded ..).zero_mem, map_zero _, by simp⟩

#print axioms vertex_map
#print axioms vertex_head
#print axioms vertex_up
#print axioms missing
#print axioms constant_eq
#print axioms on_face
#print axioms three_faces
#print axioms exact_entry
#print axioms other_entry
#print axioms face_of_boundary
#print axioms witness_support
#print axioms nonzero_face
#print axioms cycle_support
#print axioms support_pair
#print axioms lower_bound
#print axioms zero
#print axioms filled

end SixPoint.SmallBudget
