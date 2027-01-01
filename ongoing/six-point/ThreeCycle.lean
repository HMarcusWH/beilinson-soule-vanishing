import TwoCycle

/-!
Project the boundary onto the first four vertices. For even degree at
least four this is the boundary of the first five vertices. The two
negative faces of this smaller boundary constrain convex combinations
of at most two other boundaries.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof SixPoint.TwoCycle
open scoped Classical

namespace SixPoint.ThreeCycle

variable {G : Type} {d : ℕ}

private structure Word (G : Type) where
  a : G
  b : G
  c : G
  e : G

private abbrev Face (G : Type) := G × G × G

private def dot (u v : Face G) : ℚ := if u = v then 1 else 0

variable [Group G]

private def P (s : Word G) : Face G := (s.b*s.a⁻¹, s.c*s.a⁻¹, s.e*s.a⁻¹)
private def Q (s : Word G) : Face G := (s.b, s.c, s.e)
private def R (s : Word G) : Face G := (s.a, s.c, s.e)
private def S (s : Word G) : Face G := (s.a, s.b, s.e)
private def T (s : Word G) : Face G := (s.a, s.b, s.c)

private def score (s : Word G) (u : Face G) : ℚ :=
  dot u (P s) - (dot u (Q s) - (dot u (R s) - (dot u (S s) - dot u (T s))))

private def regular (s : Word G) : Prop :=
  s.a ≠ 1 ∧ s.b ≠ s.a ∧ s.c ≠ s.b ∧ s.e ≠ s.c

private def clean (u : Face G) : Prop :=
  u.1 ≠ 1 ∧ u.2.1 ≠ u.1 ∧ u.2.2 ≠ u.2.1

private def sharp (s : Word G) : Prop :=
  regular s ∧ s.b ≠ 1 ∧ s.c ≠ s.a ∧ s.e ≠ s.b

private theorem negative {s : Word G} {u : Face G} (h : score s u < 0) :
    score s u = -1 ∧ (u = Q s ∨ u = S s) := by
  have he (h : u = Q s) (h' : u = S s) : u = R s := by
    have e : s.b = s.a := congrArg Prod.fst (h.symm.trans h')
    rw [h, Q, R, e]
  unfold score dot at h ⊢
  split_ifs at h ⊢ <;> grind

private theorem lower (s : Word G) (u : Face G) : -1 ≤ score s u := by
  by_cases h : score s u < 0
  · exact (negative h).1.ge
  exact (neg_nonpos.mpr zero_le_one).trans (not_lt.mp h)

private theorem signs {s : Word G} (hs : regular s) :
    score s (Q s) = -1 ∧ score s (S s) = -1 ∧
    0 < score s (P s) ∧ 0 < score s (R s) ∧ 0 < score s (T s) := by
  obtain ⟨ha, hb, hc, he⟩ := hs
  have hp : s.e * s.a⁻¹ ≠ s.e := by simpa using ha
  have pq : P s ≠ Q s := fun h => hp (congrArg (fun x => x.2.2) h)
  have ps : P s ≠ S s := fun h => hp (congrArg (fun x => x.2.2) h)
  have qr : Q s ≠ R s := fun h => hb (congrArg Prod.fst h)
  have qs : Q s ≠ S s := fun h => hb (congrArg Prod.fst h)
  have qt : Q s ≠ T s := fun h => hb (congrArg Prod.fst h)
  have rs : R s ≠ S s := fun h => hc (congrArg (fun x => x.2.1) h)
  have st : S s ≠ T s := fun h => he (congrArg (fun x => x.2.2) h)
  simp only [score, dot, pq, ps, qr, qs, qt, rs, st, Ne.symm pq, Ne.symm ps, Ne.symm qr,
    Ne.symm qs, Ne.symm qt, Ne.symm rs, Ne.symm st, ite_true, ite_false]
  split_ifs <;> grind

private theorem cleaned {s : Word G} (h : sharp s) :
    clean (P s) ∧ clean (Q s) ∧ clean (R s) ∧ clean (S s) ∧ clean (T s) := by
  obtain ⟨⟨ha, hb, hc, he⟩, hb', hc', he'⟩ := h
  simp [clean, P, Q, R, S, T, mul_inv_eq_one, ha, hb, hc, he, hb', hc', he']

private theorem unclean {s : Word G} (h : ¬ regular s) {u : Face G} (hu : clean u) :
    score s u = 0 := by
  obtain ⟨a, b, c, e⟩ := s
  obtain ⟨x, y, z⟩ := u
  change x ≠ 1 ∧ y ≠ x ∧ z ≠ y at hu
  simp only [regular, ne_eq, not_and, not_not] at h
  by_cases h₁ : a = 1
  · subst a
    simp [score, dot, P, Q, R, S, T, hu.1]
  by_cases h₂ : b = a
  · subst b
    have hp : ¬ (x = a ∧ y = a) := by grind
    simp [score, dot, P, Q, R, S, T, hu.1, ← and_assoc, hp]
  by_cases h₃ : c = b
  · subst c
    have hp (v : G) : ¬ (x = v ∧ y = v) := by grind
    have ht : ¬ (y = b ∧ z = b) := by grind
    simp [score, dot, P, Q, R, S, T, ht]
    grind
  have h₄ := h h₁ h₂ h₃
  subst e
  have hp (v : G) : ¬ (y = v ∧ z = v) := by grind
  simp [score, dot, P, Q, R, S, T, hp]

private def Mix (x y z : Word G) : Prop :=
  ∃ f g : ℚ, 0 < f ∧ 0 < g ∧ ∀ u,
    (f+g) * score x u = f * score y u + g * score z u

variable {x y z : Word G}

private theorem Mix.symm (h : Mix x y z) : Mix x z y := by
  obtain ⟨f, g, hf, hg, h⟩ := h
  exact ⟨g, f, hg, hf, fun u => by rw [add_comm g, h, add_comm]⟩

private theorem Mix.min (h : Mix x y z) {u : Face G} (hx : score x u = -1) :
    u = Q y ∨ u = S y := by
  obtain ⟨f, g, hf, hg, h⟩ := h
  have he := h u
  rw [hx, add_mul] at he
  refine (negative (s := y) (u := u) ?_).2
  by_contra! h'
  have hy : f * (-1) < f * score y u :=
    mul_lt_mul_of_pos_left (lt_of_lt_of_le (by decide : (-1:ℚ) < 0) h') hf
  have hz := mul_le_mul_of_nonneg_left (lower z u) hg.le
  exact (add_lt_add_of_lt_of_le hy hz).ne he

private theorem Mix.matching (h : Mix x y z) (hx : regular x) :
    (x.a = y.a ∧ x.c = y.c) ∨ (x.c = x.a ∧ y.c = y.a) := by
  obtain ⟨hQ, hS, _⟩ := signs hx
  have h₁ := h.min hQ
  have h₂ := h.min hS
  have h₃ := hx.2.1
  simp only [Q, S, Prod.mk.injEq] at h₁ h₂
  grind

private theorem Mix.bad (h : Mix x y z) (hx : ¬ regular x) (hy : sharp y) : False := by
  obtain ⟨f, g, hf, hg, h⟩ := h
  obtain ⟨_, _, hp, hr, ht⟩ := signs hy.1
  obtain ⟨cp, _, cr, _, ct⟩ := cleaned hy
  have aux {u : Face G} (hu : clean u) (hv : 0 < score y u) :
      f * score y u = g ∧ (u = Q z ∨ u = S z) := by
    have e := h u
    rw [unclean hx hu, mul_zero] at e
    have hn : score z u < 0 := by
      by_contra! hn
      exact (add_pos_of_pos_of_nonneg (mul_pos hf hv) (mul_nonneg hg.le hn)).ne e
    obtain ⟨he, h'⟩ := negative hn
    rw [he, mul_neg_one, ← sub_eq_add_neg, eq_comm, sub_eq_zero] at e
    exact ⟨e, h'⟩
  obtain ⟨_, hp'⟩ := aux cp hp
  obtain ⟨er, hr'⟩ := aux cr hr
  obtain ⟨et, ht'⟩ := aux ct ht
  have hab := hy.1.2.1
  have hbc := hy.1.2.2.1
  have hce := hy.1.2.2.2
  have ha := hy.1.1
  have pr : P y ≠ R y := by
    intro e
    have he : y.e * y.a⁻¹ = y.e := congrArg (fun v => v.2.2) e
    exact ha (by simpa using he)
  have rt : R y ≠ T y := fun h' => hbc (congrArg (fun v => v.2.1) h')
  have pt : P y = T y := by grind
  have eq := mul_left_cancel₀ hf.ne' (er.trans et.symm)
  have rq : R y ≠ Q y := fun e => hab (congrArg Prod.fst e.symm)
  have rs : R y ≠ S y := fun e => hbc (congrArg (fun v => v.2.1) e)
  have tq : T y ≠ Q y := fun e => hab (congrArg Prod.fst e.symm)
  have ts : T y ≠ S y := fun e => hce (congrArg (fun v => v.2.2) e.symm)
  simp only [score, dot, pt, rt, Ne.symm rt, rq, rs, tq, ts, ite_true, ite_false] at eq
  grind

private theorem Mix.same (h : Mix x y z) (hi : sharp x ∨ sharp y ∨ sharp z) :
    x.a = y.a ∧ x.a = z.a := by
  have hx : regular x := by
    by_contra hn
    rcases hi with h' | h' | h'
    · exact hn h'.1
    · exact h.bad hn h'
    · exact h.symm.bad hn h'
  have hy := h.matching hx
  have hz := h.symm.matching hx
  unfold sharp at hi
  grind

private theorem balance {p q r : ℚ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (ht : p+q+r = 0)
    (h : ∀ u, p * score x u + q * score y u + r * score z u = 0) :
    Mix x y z ∨ Mix y x z ∨ Mix z x y := by
  have aux {a b c : ℚ} {w v t : Word G} (h₁ : 0 < b ∧ 0 < c ∨ b < 0 ∧ c < 0)
      (h₂ : a+b+c = 0) (h₃ : ∀ u, a * score w u + b * score v u + c * score t u = 0) :
      Mix w v t := by
    rcases h₁ with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · refine ⟨b, c, hb, hc, fun u => ?_⟩
      have := h₃ u
      rw [add_assoc a, add_eq_zero_iff_eq_neg] at h₂
      rw [h₂, neg_mul, add_assoc] at this
      exact (neg_add_eq_zero.mp this)
    · refine ⟨-b, -c, neg_pos.mpr hb, neg_pos.mpr hc, fun u => ?_⟩
      have := h₃ u
      rw [add_assoc a, add_eq_zero_iff_eq_neg] at h₂
      rw [← neg_add, ← h₂, neg_mul b, neg_mul c, ← neg_add]
      exact add_eq_zero_iff_eq_neg.mp ((add_assoc ..).symm.trans this)
  by_cases h₁ : 0 < q ∧ 0 < r ∨ q < 0 ∧ r < 0
  · exact .inl (aux h₁ ht h)
  by_cases h₂ : 0 < p ∧ 0 < r ∨ p < 0 ∧ r < 0
  · exact .inr (.inl (aux h₂ (by rw [add_comm q, ht]) (fun u => by rw [add_comm (_ * _), h])))
  exact .inr (.inr (aux (a := r) (b := p) (c := q) (by grind) (by grind)
    (fun u => by have := h u; grind)))

private def pack : Slat G → Word G
  | add _ (add a (add b (add c r))) => ⟨a, b, c, r.head⟩
  | _ => ⟨1, 1, 1, 1⟩

private def coord (u : Face G) : Slat G → ℚ
  | add _ (add a (add b r)) => dot u (a, b, r.head)
  | _ => 0

private theorem project {s : Slat G} (hd : 4 ≤ d) (he : Even d)
    (hs : s.len = d ∧ s.head = 1) (u : Face G) :
    test (coord u) (bd (one s)) = score (pack s) u := by
  obtain ⟨a, b, c, r, rfl, hr⟩ := prefix_four (hd.trans hs.1.ge) hs.2 (hs.1.symm ▸ he)
  have hc (t : Slat G) : (add 1 t).core = add 1 t := core_of_head rfl
  have hm (t : Slat G) : coord u (add 1 (add a (add b (add c t)))) =
      coord u (add 1 (add a (add b (tip c)))) := rfl
  simp only [test_bd, faces_add, hc, hm, faces_const, Nat.even_iff.mp hr, ite_true]
  simp only [core, tag, Slat.map, coord, head_map, pack, score, P, Q, R, S, T]
  rfl

omit [Group G] in
private theorem fresh {a : G} {s : Slat G} (h : (add a s).len < (entries (add a s)).card) :
    a ∉ entries s ∧ s.len < (entries s).card := by
  rw [entries, len] at h
  constructor
  · intro hn
    rw [Finset.card_insert_of_mem hn] at h
    exact h.not_ge (entries_le s)
  · have := Finset.card_insert_le a (entries s)
    omega

private theorem pack_sharp {s : Slat G} (hd : 4 ≤ d) (he : Even d)
    (hs : s.len = d ∧ s.head = 1) (hi : d < (entries s).card) : sharp (pack s) := by
  obtain ⟨a, b, c, r, rfl, _⟩ := prefix_four (hd.trans hs.1.ge) hs.2 (hs.1.symm ▸ he)
  obtain ⟨h₁, h⟩ := fresh (hs.1.trans_lt hi)
  obtain ⟨ha, h⟩ := fresh h
  obtain ⟨hb, h⟩ := fresh h
  obtain ⟨hc, _⟩ := fresh h
  have hm : r.head ∈ entries r := by cases r <;> simp [head, entries]
  simp only [entries, Finset.mem_insert, not_or] at h₁ ha hb
  simp only [sharp, regular, pack]
  grind

private theorem common {z : Chain G} (hd : 4 ≤ d) (he : Even d)
    (hz : z ∈ Cycle G d) (hm : z.support.card = 3)
    (hi : ∃ s ∈ z.support, d < (entries s).card) :
    ∃ a : G, ∀ s ∈ z.support, (pack s).a = a := by
  obtain ⟨s, t, u, hst, hsu, htu, h⟩ := Finset.card_eq_three.mp hm
  have hs : s ∈ z.support := by simp [h]
  have ht : t ∈ z.support := by simp [h]
  have hu : u ∈ z.support := by simp [h]
  have grade (v : Slat G) (hv : v ∈ z.support) : v.len = d ∧ v.head = 1 :=
    (Finsupp.mem_supported _ _).mp hz.1 hv
  have hc : bd z = 0 := hz.2
  rw [expand z, h, Finset.sum_insert (by simp [hst, hsu]), Finset.sum_pair htu, map_add,
    map_add, map_smul, map_smul, map_smul] at hc
  have eq (f : Slat G → ℚ) :
      z s * test f (bd (one s)) + z t * test f (bd (one t)) + z u * test f (bd (one u)) = 0 := by
    have e := congrArg (test f) hc
    simpa only [map_add, map_smul, map_zero, smul_eq_mul, add_assoc] using e
  have tot := eq (fun _ => 1)
  have et (v : Slat G) (hv : v ∈ z.support) : test (fun _ => 1) (bd (one v)) = 1 :=
    test_const v (by rw [(grade v hv).1]; omega) ((grade v hv).1.symm ▸ he)
  rw [et s hs, et t ht, et u hu, mul_one, mul_one, mul_one] at tot
  have mix := balance (x := pack s) (y := pack t) (z := pack u)
    (Finsupp.mem_support_iff.mp hs) (Finsupp.mem_support_iff.mp ht)
    (Finsupp.mem_support_iff.mp hu) tot (fun v => by
      rw [← project hd he (grade s hs), ← project hd he (grade t ht), ← project hd he (grade u hu)]
      exact eq (coord v))
  have good : sharp (pack s) ∨ sharp (pack t) ∨ sharp (pack u) := by
    obtain ⟨v, hv, hh⟩ := hi
    have hi' := pack_sharp hd he (grade v hv) hh
    simp only [h, Finset.mem_insert, Finset.mem_singleton] at hv
    grind
  have ha : (pack s).a = (pack t).a ∧ (pack s).a = (pack u).a := by
    rcases mix with mx | mx | mx
    · exact mx.same good
    · have := mx.same (by grind)
      exact ⟨this.1.symm, this.1.symm.trans this.2⟩
    · have := mx.same (by grind)
      exact ⟨this.1.symm.trans this.2, this.1.symm⟩
  refine ⟨(pack s).a, fun v hv => ?_⟩
  simp only [h, Finset.mem_insert, Finset.mem_singleton] at hv
  grind

/-- Uniform support cost in degree d. -/
def bound (d : ℕ) : ℕ :=
  max (TwoCycle.bound d) (max (3 * Degenerate.price d) (Progression.bound d 3 1))

/-- Every cycle with at most three terms fills in every group in even
degrees at least four. No diagonal or exterior witness is required. -/
theorem fill {z : Chain G} (hd : 4 ≤ d) (he : Even d)
    (hz : z ∈ Cycle G d) (hm : z.support.card ≤ 3) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧ v.support.card ≤ bound d := by
  by_cases h₂ : z.support.card ≤ 2
  · obtain ⟨v, hv, hb, hc⟩ := TwoCycle.fill hd he hz h₂
    exact ⟨v, hv, hb, le_max_of_le_left hc⟩
  by_cases h : ∀ s ∈ z.support, (entries s).card ≤ d
  · obtain ⟨v, hv, hb, hc⟩ := Degenerate.fill hz h
    exact ⟨v, hv, hb, le_max_of_le_right (le_max_of_le_left
      (hc.trans (Nat.mul_le_mul_right _ hm)))⟩
  push Not at h
  obtain ⟨a, ha⟩ := common hd he hz (by omega) h
  have heads : ∀ t ∈ (raw z).support, t.head = 1 ∨ t.head = a := by
    intro t ht
    rw [expand z, map_sum] at ht
    obtain ⟨s, hs, hu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
    rw [map_smul, raw_one] at hu
    have hb := Finsupp.mem_support_iff.mp (Finsupp.support_smul hu)
    rw [ofIntegral_apply, Int.cast_ne_zero] at hb
    have hl : s.len = d ∧ s.head = 1 := (Finsupp.mem_supported _ _).mp hz.1 hs
    have h₂' := ha s hs
    obtain ⟨x, y, w, r, rfl, _⟩ := prefix_four (hd.trans hl.1.ge) hl.2 (hl.1.symm ▸ he)
    cases touches_bord hb with
    | first => exact .inr h₂'
    | later => exact .inl rfl
  obtain ⟨v, hv, hb, hc⟩ := Progression.two_heads (by omega) hz hm 1 a heads
  exact ⟨v, hv, hb, le_max_of_le_right (le_max_of_le_right hc)⟩

#print axioms fill

end SixPoint.ThreeCycle
