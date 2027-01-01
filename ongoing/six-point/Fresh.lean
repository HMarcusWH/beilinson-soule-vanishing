import Diagonal
import Abelian

/-!
Relative subdivision of homogeneous bar chains. Leave every simplex with
distinct images of its vertices fixed. On any other simplex, cone the
already subdivided boundary at an equivariantly chosen vertex whose image
is new. The homotopy descends to normalized chains and fixes prescribed
boundaries consisting of simplices with distinct vertex images.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.SmallBudget SixPoint.Elimination
open scoped Classical

namespace WeightProof.Fresh

open Cone

variable {G H : Type} [Group G] {d : ℕ}

/-- Only the images within a single tuple have to be distinct. -/
def Good (f : G → H) (d : ℕ) (x : Chain G) : Prop :=
  ∀ s ∈ x.support, d < (entries (s.map f)).card

/-- An image that avoids every prescribed finite set. -/
def Ample (f : G → H) : Prop := ∀ S : Finset H, ∃ v, f v ∉ S

variable {f : G → H}

/-- The vertex colors admit injective right translations. Coset labels suffice. -/
def Config (f : G → H) : Prop :=
  Ample f ∧ ∀ a : G, ∃ e : H → H, Function.Injective e ∧ ∀ x, f (x * a) = e (f x)

private theorem map_tag_count (hf : Config f) (s : Slat G) (a : G) :
    (entries ((s.tag a).map f)).card = (entries (s.map f)).card := by
  obtain ⟨e, hi, he⟩ := hf.2 a
  have ht : (s.tag a).map f = (s.map f).map e := by
    rw [tag, map_map, map_map]
    exact congrArg (fun g => s.map g) (funext he)
  rw [ht, entries_map, Finset.card_image_of_injective _ hi]

omit [Group G] in
private theorem good_map {x : Chain G} (h : Good f d x) (g : Slat G → Slat G)
    (e : ∀ s, (entries ((g s).map f)).card = (entries (s.map f)).card) :
    Good f d (x.mapDomain g) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  rw [e]
  exact h _ hs

private theorem good_shift (hf : Config f) {x : Chain G} (h : Good f d x) (a : G) :
    Good f d (shift a x) := good_map h (tag a) fun s => map_tag_count hf s a

private theorem good_normal (hf : Config f) {x : Chain G} (h : Good f d x) :
    Good f d (N x) := good_map h core fun s => map_tag_count hf s _

omit [Group G] in
private theorem good_face {s : Slat G} (h : d+1 < (entries (s.map f)).card) :
    Good f d (raw (one s)) := by
  intro t ht
  rw [raw_one, Finsupp.mem_support_iff, ofIntegral_apply, Int.cast_ne_zero] at ht
  obtain ⟨v, hv⟩ := missing (touches_bord ht)
  have he : entries (s.map f) ⊆ insert (f v) (entries (t.map f)) := by
    rw [entries_map, entries_map]
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    rcases hv x (mem_entries.mp hx) with rfl | hx'
    · exact Finset.mem_insert_self ..
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, mem_entries.mpr hx', rfl⟩)
  have := h.trans_le ((Finset.card_le_card he).trans (Finset.card_insert_le ..))
  omega

variable (hf : Config f)

private def pick (hf : Config f) (x : Chain G) : G :=
  (hf.1 ((labels x).image f)).choose

private def apex (hf : Config f) (s : Slat G) (x : Chain G) : G :=
  pick hf (shift s.head⁻¹ x) * s.head

private theorem apex_tag (s : Slat G) (x : Chain G) (a : G) :
    apex hf (s.tag a) (shift a x) = apex hf s x * a := by
  have he : shift (s.tag a).head⁻¹ (shift a x) = shift s.head⁻¹ x := by
    rw [← shift_mul, head_tag, mul_inv_rev, mul_inv_cancel_left]
  rw [apex, apex, he, head_tag, mul_assoc]

private theorem fresh_cone {x : Chain G} (hx : Good f d x) (s : Slat G) :
    Good f (d+1) (cone (apex hf s x) x) := by
  let y := shift s.head⁻¹ x
  let v := (hf.1 ((labels y).image f)).choose
  have hv : f v ∉ (labels y).image f := (hf.1 _).choose_spec
  have hy : Good f d y := good_shift hf hx _
  have hg : Good f (d+1) (cone v y) := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (f := add v) (s := y) hu)
    have hn : f v ∉ entries (t.map f) := by
      rw [entries_map]
      exact fun he => hv (Finset.image_mono _ (show entries t ⊆ labels y from
        fun p hp => Finset.mem_biUnion.mpr ⟨t, ht, hp⟩) he)
    rw [Slat.map, entries, Finset.card_insert_of_notMem hn]
    exact Nat.succ_lt_succ (hy _ ht)
  have he : shift s.head (cone v y) = cone (apex hf s x) x := by
    have e : shift s.head y = x := by
      unfold y
      rw [← shift_mul, inv_mul_cancel, shift_one]
    rw [shift, send_cone]
    exact congrArg (cone (v * s.head)) e
  rw [← he]
  exact good_shift hf hg _

private def P (hf : Config f) : ℕ → Chain G →ₗ[ℚ] Chain G
  | 0 => 0
  | n+1 => Finsupp.linearCombination ℚ (fun s =>
      if n+1 < (entries (s.map f)).card then 0 else
        let x := one s - P hf n (raw (one s))
        cone (apex hf s (raw x)) x)

private theorem P_single (d : ℕ) (s : Slat G) :
    P hf (d+1) (one s) = if d+1 < (entries (s.map f)).card then 0 else
      let x := one s - P hf d (raw (one s))
      cone (apex hf s (raw x)) x := by
  rw [P, one, Finsupp.linearCombination_single, one_smul]
  rfl

private theorem fixed {x : Chain G} (h : Good f d x) : P hf d x = 0 := by
  cases d with
  | zero => simp [P]
  | succ d =>
    rw [expand x, map_sum]
    exact Finset.sum_eq_zero fun s hs => by
      rw [map_smul, P_single, ite_eq_left (h _ hs), smul_zero]

private theorem equivariant (d : ℕ) (a : G) (x : Chain G) :
    P hf d (shift a x) = shift a (P hf d x) := by
  induction d generalizing x with
  | zero => simp [P]
  | succ d ih =>
    have h (s : Slat G) : P hf (d+1) (shift a (one s)) = shift a (P hf (d+1) (one s)) := by
      have ht : shift a (one s) = one (s.tag a) := send_one _ _
      have hr (x : Chain G) : raw (shift a x) = shift a (raw x) := raw_send _ _
      rw [ht, P_single, P_single, map_tag_count hf]
      split
      · rw [map_zero]
      dsimp only
      rw [← ht, hr, ih, ← map_sub, hr, apex_tag]
      exact (send_cone _ _ _).symm
    rw [expand x]
    simp only [map_sum, map_smul, h]

/-- Per-simplex support bound for the homotopy. -/
def price : ℕ → ℕ
  | 0 => 0
  | d+1 => 1 + (d+2) * price d

private theorem P_cost {z : Chain G} (hz : z ∈ Degree G d) :
    P hf d z ∈ Degree G (d+1) ∧ (P hf d z).support.card ≤ z.support.card * price d := by
  induction d generalizing z with
  | zero => simp [P]
  | succ d ih =>
    have hsingle (s : Slat G) (hs : s ∈ z.support) :
        P hf (d+1) (one s) ∈ Degree G (d+2) ∧
        (P hf (d+1) (one s)).support.card ≤ price (d+1) := by
      have hl : s.len = d+1 := (Finsupp.mem_supported _ _).mp hz hs
      have ho : one s ∈ Degree G (d+1) := Finsupp.single_mem_supported _ _ hl
      have hc : (raw (one s)).support.card ≤ d+2 :=
        (raw_bound ho).trans ((Nat.mul_le_mul_right _ (one_bound s)).trans (Nat.one_mul _).le)
      obtain ⟨hg, hs'⟩ := ih (raw_degree ho)
      rw [P_single, price]
      split
      · simp
      exact ⟨cone_degree _ ((Degree G _).sub_mem ho hg), (map_bound (add _) _).trans
        ((sub_bound ..).trans (Nat.add_le_add (one_bound _)
          (hs'.trans (Nat.mul_le_mul_right _ hc))))⟩
    have e := congrArg (P hf (d+1)) (expand z)
    simp only [map_sum, map_smul] at e
    rw [e]
    exact ⟨(Degree G _).sum_mem fun s hs => (Degree G _).smul_mem _ (hsingle s hs).1,
      sum_bound _ _ _ fun s hs => (Finset.card_le_card Finsupp.support_smul).trans
        (hsingle s hs).2⟩

private def A (hf : Config f) (d : ℕ) : Chain G →ₗ[ℚ] Chain G :=
  LinearMap.id - raw.comp (P hf d) - (P hf (d-1)).comp raw

private theorem good_A {x : Chain G} (hx : x ∈ Degree G d) : Good f d (A hf d x) := by
  induction d generalizing x with
  | zero =>
    have he : A hf 0 x = x := by simp [A, P]
    rw [he]
    intro s _
    have hn : (entries (s.map f)).Nonempty := by cases s <;> simp [Slat.map, entries]
    exact Finset.card_pos.mpr hn
  | succ d ih =>
    have hsingle (s : Slat G) (hl : s.len = d+1) : Good f (d+1) (A hf (d+1) (one s)) := by
      have ho : one s ∈ Degree G (d+1) := Finsupp.single_mem_supported _ _ hl
      have hd : raw (one s) ∈ Degree G d := raw_degree ho
      let y := one s - P hf d (raw (one s))
      have hy : y ∈ Degree G (d+1) := (Degree ..).sub_mem ho (P_cost hf hd).1
      have er : A hf d (raw (one s)) = raw y := by
        simp only [A, y, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
          raw_raw, map_zero, sub_zero, map_sub]
      have hgood : Good f d (raw y) := er ▸ ih hd
      simp only [A, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        Nat.add_sub_cancel, P_single]
      split
      · rename_i h
        rw [map_zero, sub_zero, fixed hf (good_face h), sub_zero]
        intro t ht
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ht)]
        exact h
      · change Good f (d+1) (one s - raw (cone (apex hf s (raw y)) y) - P hf d (raw (one s)))
        rw [sub_right_comm, raw_cone, eps_zero (by omega) hy, zero_smul, sub_zero]
        change Good f (d+1) (y - (y - cone (apex hf s (raw y)) (raw y)))
        rw [sub_sub_cancel]
        exact fresh_cone hf hgood _
    intro t ht
    rw [expand x, map_sum] at ht
    obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
    rw [map_smul] at h
    exact hsingle s ((Finsupp.mem_supported _ _).mp hx hs) t (Finsupp.support_smul h)

/-- Replace a chain by one whose vertex images are pairwise distinct
on each simplex. A boundary already having this property stays fixed. -/
theorem color (hf : Config f) {z : Chain G} (hz : z ∈ Graded G d) (hb : Good f (d-1) (bd z)) :
    ∃ u ∈ Graded G (d+1), u.support.card ≤ z.support.card * price d ∧
      Good f d (z - bd u) := by
  obtain ⟨hg, hs⟩ := P_cost hf (graded_le hz)
  refine ⟨N (P hf d z), N_graded hg, (map_bound core _).trans hs, ?_⟩
  have hh := good_normal hf (good_A hf (graded_le hz))
  have desc := through_N (P hf (d-1)) (fun a => ⟨a, equivariant hf _ a⟩)
  simp only [A, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    map_sub, N_eq hz] at hh
  rw [← desc (raw z), ← bd_eq z, fixed hf hb, map_zero, sub_zero] at hh
  rw [bd_N, bd_eq]
  exact hh

/-- A homomorphism with infinite image gives such a coloring. -/
theorem relative [Group H] {f : G →* H} (hf : Ample f) {z : Chain G}
    (hz : z ∈ Graded G d) (hb : Good f (d-1) (bd z)) :
    ∃ u ∈ Graded G (d+1), u.support.card ≤ z.support.card * price d ∧
      Good f d (z - bd u) := by
  exact color ⟨hf, fun a => ⟨fun y => y * f a, fun _ _ => mul_right_cancel,
    fun x => map_mul f x a⟩⟩ hz hb

#print axioms color
#print axioms relative

end WeightProof.Fresh
