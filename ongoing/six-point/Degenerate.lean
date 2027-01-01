import Cone
import Mathlib.Tactic.Abel

/-!
A quantitative alternating projection on homogeneous bar chains. Averaging
over the vertices is equivariant under right translation, so the homotopy
descends to coinvariants. A repeated vertex can occur in any two positions.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone
open scoped Classical

namespace SixPoint.Degenerate

variable {G : Type} {d : ℕ}

private inductive Swap : Slat G → Slat G → Prop
  | edge (u v : G) : Swap (add u (tip v)) (add v (tip u))
  | front (u v : G) (s : Slat G) : Swap (add u (add v s)) (add v (add u s))
  | later (v : G) {s t : Slat G} (h : Swap s t) : Swap (add v s) (add v t)

private theorem Swap.data {s t : Slat G} (h : Swap s t) :
    0 < s.len ∧ s.len = t.len ∧ entries s = entries t := by
  induction h with
  | edge => simp [len, entries, Finset.pair_comm]
  | front => simp [len, entries, Finset.insert_comm]
  | later _ _ ih => simp [len, entries, ih.2.1, ih.2.2]

private def Alt (d : ℕ) (f : Chain G →ₗ[ℚ] Chain G) : Prop :=
  ∀ ⦃s t : Slat G⦄, Swap s t → s.len = d → f (one s) + f (one t) = 0

private theorem Alt.tail {f : Chain G →ₗ[ℚ] Chain G} (h : Alt (d+1) f) (v : G) :
    Alt d (f.comp (cone v)) := by
  intro s t e hs
  simp only [LinearMap.comp_apply, cone_one]
  exact h (.later v e) (congrArg (·+1) hs)

private theorem raw_edge (u v : G) :
    raw (one (add u (tip v))) = one (tip v) - one (tip u) := by
  rw [← cone_one, raw_cone, ε_one, aug, raw_one, bord]
  simp

private theorem raw_front (u v : G) (s : Slat G) :
    raw (one (add u (add v s))) + raw (one (add v (add u s))) =
    cone u (cone v (raw (one s))) + cone v (cone u (raw (one s))) +
      ε (one s) • (one (add u (tip v)) + one (add v (tip u))) := by
  simp only [← cone_one, raw_cone, ε_cone, zero_smul, sub_zero, map_sub, map_smul, smul_add]
  abel

private theorem Alt.boundary {f : Chain G →ₗ[ℚ] Chain G} (h : Alt d f) :
    Alt (d+1) (f.comp raw) := by
  intro s t e hs
  induction e generalizing d f with
  | edge u v =>
    simp only [LinearMap.comp_apply, raw_edge, map_sub]
    abel
  | front u v s =>
    have hd : s.len + 1 = d := Nat.succ.inj hs
    have hc : f (cone u (cone v (raw (one s)))) + f (cone v (cone u (raw (one s)))) = 0 := by
      have hp : ∀ t ∈ (raw (one s)).support, t.len + 1 = s.len := by
        intro t ht
        rw [raw_one, Finsupp.mem_support_iff, ofIntegral_apply, Int.cast_ne_zero] at ht
        exact (len_bord ht).symm
      rw [expand (raw (one s))]
      simp only [map_sum, map_smul, cone_one, ← Finset.sum_add_distrib, ← smul_add]
      exact Finset.sum_eq_zero fun t ht => by
        rw [h (.front u v t) (by simp only [len, hp t ht, hd]), smul_zero]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add, raw_front,
      map_add, map_add, hc, zero_add]
    cases s with
    | tip a => rw [map_smul, map_add, h (.edge u v) hd, smul_zero]
    | add => simp [ε_one, aug]
  | later v e ih =>
    rename_i s t
    obtain ⟨hp, hl, _⟩ := e.data
    have he := Nat.succ.inj hs
    subst d
    have hε (x : Slat G) (hx : 0 < x.len) : ε (one x) = 0 := by
      cases x with
      | tip => exact False.elim ((Nat.lt_irrefl _) hx)
      | add => simp [ε_one, aug]
    have hb := h e rfl
    cases hn : s.len with
    | zero => omega
    | succ n =>
      rw [hn] at h
      have ha := ih (h.tail v) hn
      simp only [LinearMap.comp_apply] at ha
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← cone_one, ← cone_one, raw_cone,
        raw_cone, hε s hp, hε t (hl ▸ hp), zero_smul, sub_zero, sub_zero, map_sub, map_sub,
        sub_add_sub_comm, hb, ha, sub_zero]

private theorem Alt.fixed {f : Chain G →ₗ[ℚ] Chain G} (h : Alt d f)
    {s : Slat G} (e : Swap s s) (hs : s.len = d) : f (one s) = 0 := by
  ext t
  have he := DFunLike.congr_fun (h e hs) t
  rw [Finsupp.add_apply] at he
  exact add_self_eq_zero.mp he

private theorem Alt.returns {s : Slat G} {f : Chain G →ₗ[ℚ] Chain G}
    (h : Alt (s.len + 1) f) (u : G) (hu : u ∈ entries s) :
    f (one (add u s)) = 0 := by
  induction s generalizing f with
  | tip v =>
    simp only [entries, Finset.mem_singleton] at hu
    subst v
    exact h.fixed (.edge u u) rfl
  | add v s ih =>
    rw [entries, Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · exact h.fixed (.front u u s) rfl
    have he := ih (h.tail v) hu
    rw [LinearMap.comp_apply, cone_one] at he
    simpa only [he, add_zero] using h (.front u v s) rfl

private theorem Alt.repeated {s : Slat G} {f : Chain G →ₗ[ℚ] Chain G}
    (h : Alt s.len f) (hs : (entries s).card ≤ s.len) : f (one s) = 0 := by
  induction s generalizing f with
  | tip v => simp [entries, len] at hs
  | add v s ih =>
    by_cases hv : v ∈ entries s
    · exact h.returns v hv
    rw [entries, len, Finset.card_insert_of_notMem hv] at hs
    rw [len] at h
    simpa only [LinearMap.comp_apply, cone_one] using ih (h.tail v) (Nat.le_of_succ_le_succ hs)

/-! The cone at the mean of a nonempty vertex set. -/

private def mean (S : Finset G) : Chain G →ₗ[ℚ] Chain G :=
  (S.card : ℚ)⁻¹ • ∑ v ∈ S, cone v

private theorem mean_apply (S : Finset G) (x : Chain G) :
    mean S x = (S.card : ℚ)⁻¹ • ∑ v ∈ S, cone v x := by
  rw [mean, LinearMap.smul_apply, LinearMap.sum_apply]

private theorem mean_raw {S : Finset G} (hs : S.Nonempty) (x : Chain G) (hx : ε x = 0) :
    raw (mean S x) = x - mean S (raw x) := by
  have hn : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne'
  simp only [mean_apply, map_smul, map_sum, raw_cone, hx, zero_smul, sub_zero,
    Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_sub, inv_smul_smul₀ hn]

private theorem mean_degree (S : Finset G) {x : Chain G} (hx : x ∈ Degree G d) :
    mean S x ∈ Degree G (d+1) := by
  rw [mean_apply]
  exact (Degree G _).smul_mem _ ((Degree G _).sum_mem fun _ _ => cone_degree _ hx)

private theorem mean_cost (S : Finset G) (x : Chain G) :
    (mean S x).support.card ≤ S.card * x.support.card := by
  rw [mean_apply]
  exact (Finset.card_le_card Finsupp.support_smul).trans
    (sum_bound _ _ _ fun v _ => map_bound (add v) x)

private theorem entries_bound (s : Slat G) : (entries s).card ≤ s.len + 1 := by
  induction s with
  | tip => simp [entries, len]
  | add v s ih => exact (Finset.card_insert_le v (entries s)).trans (Nat.succ_le_succ ih)

private theorem entries_nonempty (s : Slat G) : (entries s).Nonempty := by
  cases s <;> simp [entries]

/-! Construct a homotopy from the identity to an alternating map. -/

private def P : ℕ → Chain G →ₗ[ℚ] Chain G
  | 0 => 0
  | d+1 => Finsupp.linearCombination ℚ
      (fun s => mean (entries s) (one s - P d (raw (one s))))

private theorem P_single (d : ℕ) (s : Slat G) :
    P (d+1) (one s) = mean (entries s) (one s - P d (raw (one s))) := by
  rw [P, one, Finsupp.linearCombination_single, one_smul]
  rfl

private theorem P_aug (d : ℕ) (x : Chain G) : ε (P d x) = 0 := by
  cases d with
  | zero => simp [P]
  | succ d =>
    rw [expand x]
    simp only [map_sum, map_smul, P_single, mean_apply, ε_cone, Finset.sum_const_zero, smul_zero]

private def A (d : ℕ) : Chain G →ₗ[ℚ] Chain G :=
  LinearMap.id - raw.comp (P d) - (P (d-1)).comp raw

private theorem A_rec {s : Slat G} (hs : s.len = d+1) :
    A (d+1) (one s) = mean (entries s) (A d (raw (one s))) := by
  have hp : ε (one s) = 0 := by
    cases s with
    | tip => simp [len] at hs
    | add => simp [ε_one, aug]
  have he : ε (one s - P d (raw (one s))) = 0 := by rw [map_sub, hp, P_aug, sub_zero]
  simp only [A, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    Nat.add_sub_cancel, P_single, mean_raw (entries_nonempty s) _ he, raw_raw, map_zero,
    sub_zero]
  simp only [map_sub]
  abel

private theorem A_alt (d : ℕ) : Alt d (A (G := G) d) := by
  induction d with
  | zero =>
    intro s t e hs
    exact False.elim (e.data.1.ne hs.symm)
  | succ d ih =>
    intro s t e hs
    have he := ih.boundary e hs
    simp only [LinearMap.comp_apply] at he
    rw [A_rec hs, A_rec (e.data.2.1.symm.trans hs), e.data.2.2, ← map_add, he, map_zero]

/-- Uniform per-simplex support cost for the homotopy. -/
def price : ℕ → ℕ
  | 0 => 0
  | d+1 => (d+2) * (1 + (d+2) * price d)

private theorem P_cost {z : Chain G} (hz : z ∈ Degree G d) :
    P d z ∈ Degree G (d+1) ∧ (P d z).support.card ≤ z.support.card * price d := by
  induction d generalizing z with
  | zero => simp [P]
  | succ d ih =>
    have hsingle (s : Slat G) (hs : s ∈ z.support) :
        P (d+1) (one s) ∈ Degree G (d+2) ∧ (P (d+1) (one s)).support.card ≤ price (d+1) := by
      have hl : s.len = d+1 := (Finsupp.mem_supported _ _).mp hz hs
      have ho : one s ∈ Degree G (d+1) := Finsupp.single_mem_supported _ _ hl
      have hc : (raw (one s)).support.card ≤ d+2 :=
        (raw_bound ho).trans ((Nat.mul_le_mul_right _ (one_bound s)).trans (Nat.one_mul _).le)
      obtain ⟨hg, hs'⟩ := ih (raw_degree ho)
      rw [P_single, price]
      exact ⟨mean_degree _ ((Degree G _).sub_mem ho hg), (mean_cost ..).trans
        (Nat.mul_le_mul ((entries_bound s).trans (by rw [hl]))
          ((sub_bound ..).trans (Nat.add_le_add (one_bound _)
            (hs'.trans (Nat.mul_le_mul_right _ hc)))))⟩
    have e := congrArg (P (d+1)) (expand z)
    simp only [map_sum, map_smul] at e
    rw [e]
    exact ⟨(Degree G _).sum_mem fun s hs => (Degree G _).smul_mem _ (hsingle s hs).1,
      sum_bound _ _ _ fun s hs => (Finset.card_le_card Finsupp.support_smul).trans
        (hsingle s hs).2⟩

private theorem mean_send (f : G → G) (hf : Function.Injective f) (s : Slat G) (x : Chain G) :
    mean (entries (s.map f)) (send f x) = send f (mean (entries s) x) := by
  have he : entries (s.map f) = (entries s).image f := by
    induction s with
    | tip => simp [Slat.map, entries]
    | add _ _ ih => simp [Slat.map, entries, ih]
  rw [he, mean_apply, mean_apply, Finset.card_image_of_injective _ hf,
    Finset.sum_image hf.injOn, map_smul, map_sum]
  simp only [send_cone]

private theorem P_send (f : G → G) (hf : Function.Injective f) (d : ℕ) (x : Chain G) :
    P d (send f x) = send f (P d x) := by
  induction d generalizing x with
  | zero => simp [P]
  | succ d ih =>
    rw [expand x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [send_one, P_single, P_single, ← send_one, raw_send, ih, ← map_sub, mean_send f hf]

/-- Every cycle supported on tuples with a repeated vertex fills at a
cost linear in support. The ambient group and degree are arbitrary. -/
theorem fill [Group G] {z : Chain G} (hz : z ∈ Cycle G d)
    (h : ∀ s ∈ z.support, (entries s).card ≤ d) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧ v.support.card ≤ z.support.card * price d := by
  have ha : A d z = 0 := by
    rw [expand z, map_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hl : s.len = d := ((Finsupp.mem_supported _ _).mp hz.1 hs).1
    rw [map_smul, ← hl, (A_alt s.len).repeated (h s hs |>.trans hl.ge), smul_zero]
  obtain ⟨hg, hc⟩ := P_cost (graded_le hz.1)
  refine ⟨N (P d z), N_graded hg, ?_, (map_bound core _).trans hc⟩
  have desc := through_N (P (G := G) (d-1))
    (fun a => ⟨a, P_send _ (fun _ _ h' => mul_right_cancel h') _⟩)
  have he : N (raw z) = 0 := by rw [← bd_eq]; exact hz.2
  have hn := congrArg N ha
  simp only [A, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub,
    N_eq hz.1, map_zero] at hn
  rw [← desc (raw z), he, map_zero, map_zero, sub_zero, sub_eq_zero] at hn
  rw [bd_N, bd_eq, ← hn]

#print axioms fill

/-! The alternating map is also useful before passing to coinvariants. -/

/-- The equivariant alternating chain map given by the mean-cone homotopy. -/
def alternate (d : ℕ) : Chain G →ₗ[ℚ] Chain G := A d

def altCost (d : ℕ) : ℕ := 1 + price d * (d+2) + (d+1) * price (d-1)

theorem alternate_zero (x : Chain G) : alternate 0 x = x := by
  simp [alternate,A,P]

theorem alternate_recur {s : Slat G} (hs : s.len = d+1) :
    alternate (d+1) (one s) = ((entries s).card : ℚ)⁻¹ •
      ∑ v ∈ entries s, cone v (alternate d (raw (one s))) := by
  rw [alternate, A_rec hs, mean_apply]
  rfl

theorem alternate_kill {s : Slat G} (hl : s.len = d) (hs : (entries s).card ≤ d) :
    alternate d (one s) = 0 := by
  subst d
  exact (A_alt s.len).repeated hs

theorem alternate_raw (d : ℕ) (x : Chain G) :
    raw (alternate d x) = alternate (d-1) (raw x) := by
  simp only [alternate, A, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    map_sub, raw_raw, map_zero, sub_zero]

theorem alternate_send (f : G → G) (hf : Function.Injective f) (d : ℕ) (x : Chain G) :
    alternate d (send f x) = send f (alternate d x) := by
  simp only [alternate, A, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    map_sub, P_send f hf, raw_send]

theorem alternate_degree {x : Chain G} (hx : x ∈ Degree G d) :
    alternate d x ∈ Degree G d ∧ (alternate d x).support.card ≤ x.support.card * altCost d := by
  obtain ⟨hp,cp⟩ := P_cost hx
  obtain ⟨hq,cq⟩ := P_cost (raw_degree hx)
  have he : raw (P d x) ∈ Degree G d := by simpa only [Nat.add_sub_cancel] using raw_degree hp
  have he' : P (d-1) (raw x) ∈ Degree G d := by
    cases d with
    | zero => rw [raw_zero hx, map_zero]; exact (Degree G 0).zero_mem
    | succ d => simpa only [Nat.add_sub_cancel] using hq
  change x - raw (P d x) - P (d-1) (raw x) ∈ Degree G d ∧ _
  refine ⟨(Degree G d).sub_mem ((Degree G d).sub_mem hx he) he', ?_⟩
  have h₁ := (raw_bound hp).trans (Nat.mul_le_mul_right _ cp)
  have h₂ := cq.trans (Nat.mul_le_mul_right _ (raw_bound hx))
  refine (sub_bound (x - raw (P d x)) (P (d-1) (raw x))).trans
    ((Nat.add_le_add ((sub_bound x _).trans (Nat.add_le_add_left h₁ _)) h₂).trans ?_)
  rw [altCost, Nat.mul_add x.support.card (1+_), Nat.mul_add x.support.card 1, Nat.mul_one,
    ← Nat.mul_assoc x.support.card (price d), ← Nat.mul_assoc x.support.card (d+1)]

theorem alternate_N [Group G] (d : ℕ) (x : Chain G) :
    N (alternate d (N x)) = N (alternate d x) :=
  through_N _ (fun g => ⟨g, alternate_send _ (fun _ _ h => mul_right_cancel h) _⟩) x

theorem alternate_homotopy [Group G] {z : Chain G} (hz : z ∈ Cycle G d) :
    ∃ v ∈ Graded G (d+1), N (alternate d z) = z - bd v ∧
      v.support.card ≤ z.support.card * price d := by
  obtain ⟨hg, hc⟩ := P_cost (graded_le hz.1)
  refine ⟨N (P d z), N_graded hg, ?_, (map_bound core _).trans hc⟩
  have desc := through_N (P (G := G) (d-1))
    (fun a => ⟨a, P_send _ (fun _ _ h' => mul_right_cancel h') _⟩)
  have he : N (raw z) = 0 := by rw [← bd_eq]; exact hz.2
  rw [bd_N, bd_eq]
  simp only [alternate, A, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    map_sub, N_eq hz.1]
  rw [← desc (raw z), he, map_zero, map_zero, sub_zero]

#print axioms alternate_zero
#print axioms alternate_recur
#print axioms alternate_kill
#print axioms alternate_raw
#print axioms alternate_send
#print axioms alternate_degree
#print axioms alternate_N
#print axioms alternate_homotopy

end SixPoint.Degenerate
