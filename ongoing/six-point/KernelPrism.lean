import Cone
import Mathlib.Tactic.Abel

/-!
A quantitative prism over a map with finite kernel. Each vertex of
the source is replaced by the mean of its fibre. The resulting operator
factors through the image on tuples and is homotopic to the identity.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open scoped Classical

namespace WeightProof.KernelPrism

open Cone

variable {G H : Type} [Group G] [Group H] {d : ℕ}

private def avg (U : Subgroup G) [Fintype U] (v : G) : Chain G →ₗ[ℚ] Chain G :=
  (Fintype.card U : ℚ)⁻¹ • ∑ a : U, cone (a.val * v)

variable (U : Subgroup G) [Fintype U]

private theorem avg_apply (v : G) (x : Chain G) :
    avg U v x = (Fintype.card U : ℚ)⁻¹ • ∑ a : U, cone (a.val * v) x := by
  rw [avg, LinearMap.smul_apply, LinearMap.sum_apply]

private theorem avg_translate (v t : G) (x : Chain G) :
    avg U (v*t) (shift t x) = shift t (avg U v x) := by
  simp only [avg_apply, map_smul, map_sum, shift, send_cone, mul_assoc]

private theorem avg_raw (v : G) (x : Chain G) (hx : ε x = 0) :
    raw (avg U v x) = x - avg U v (raw x) := by
  have hn : (Fintype.card U : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avg_apply, map_smul, map_sum, raw_cone, hx, zero_smul, sub_zero,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_sub, inv_smul_smul₀ hn]

private theorem avg_degree (v : G) {x : Chain G} (hx : x ∈ Degree G d) :
    avg U v x ∈ Degree G (d+1) := by
  rw [avg_apply]
  exact (Degree G _).smul_mem _ ((Degree G _).sum_mem fun _ _ => cone_degree _ hx)

private theorem avg_cost (v : G) (x : Chain G) :
    (avg U v x).support.card ≤ Fintype.card U * x.support.card := by
  rw [avg_apply, ← Finset.card_univ]
  exact (Finset.card_le_card Finsupp.support_smul).trans
    (sum_bound _ _ _ fun a _ => map_bound (add (a.val * v)) x)

private def step : Slat G → Chain G
  | tip v => avg U v (one (tip v))
  | add v s => avg U v (one (add v s) - step s)

private def P : Chain G →ₗ[ℚ] Chain G :=
  Finsupp.linearCombination ℚ (step U)

private theorem P_single (s : Slat G) : P U (one s) = step U s := by
  rw [P, one, Finsupp.linearCombination_single, one_smul]

private theorem P_cone (v : G) (x : Chain G) :
    P U (cone v x) = avg U v (cone v x - P U x) := by
  rw [expand x]
  simp only [map_sum, map_smul, cone_one, P_single, step,
    ← Finset.sum_sub_distrib, ← smul_sub]

private theorem P_aug (s : Slat G) : ε (P U (one s)) = 0 := by
  cases s <;> simp only [P_single, step, avg_apply, map_smul, map_sum, ε_cone,
    Finset.sum_const_zero, smul_zero]

private theorem P_translate (t : G) (x : Chain G) :
    P U (shift t x) = shift t (P U x) := by
  have h (s : Slat G) : P U (shift t (one s)) = shift t (P U (one s)) := by
    induction s with
    | tip v =>
      have ht : shift t (one (tip v)) = one (tip (v*t)) := send_one _ _
      rw [ht, P_single, P_single, step, step, ← ht, avg_translate]
    | add v s ih =>
      have ht : shift t (cone v (one s)) = cone (v*t) (shift t (one s)) := send_cone _ _ _
      rw [← cone_one, ht, P_cone, ih, ← ht, ← map_sub, avg_translate, P_cone]
  rw [expand x]
  simp only [map_sum, map_smul, h]

private def remainder : Chain G →ₗ[ℚ] Chain G :=
  LinearMap.id - raw.comp (P U) - (P U).comp raw

private theorem remainder_add (v : G) (s : Slat G) :
    remainder U (one (add v s)) = avg U v (remainder U (one s)) := by
  have hz : ε (cone v (one s) - P U (one s)) = 0 := by
    rw [map_sub, ε_cone, P_aug, sub_zero]
  have ht : P U (one (tip v)) = avg U v (one (tip v)) := by rw [P_single, step]
  simp only [remainder, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
  rw [← cone_one, P_cone, avg_raw U _ _ hz, map_sub raw, raw_cone,
    map_sub (P U), map_sub (P U), P_cone, map_smul, ht]
  simp only [map_sub (avg U v), map_smul]
  abel

private theorem remainder_tip (v : G) :
    remainder U (one (tip v)) =
      (Fintype.card U : ℚ)⁻¹ • ∑ a : U, one (tip (a.val * v)) := by
  have hn : (Fintype.card U : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hz : raw (one (tip v)) = 0 := by simp [raw_one, bord]
  simp only [remainder, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    P_single, step, hz, map_zero, sub_zero, avg_apply, map_smul, map_sum,
    raw_cone, ε_one, aug, Int.cast_one, one_smul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_sub,
    inv_smul_smul₀ hn, sub_sub_cancel]

variable (L : G →* H) [Fintype L.ker]

private theorem same (s t : Slat G) (e : s.map L = t.map L) :
    remainder L.ker (one s) = remainder L.ker (one t) := by
  have factor {v w : G} (h : L v = L w) : ∃ a : L.ker, v = a.val * w :=
    ⟨⟨v*w⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]⟩,
      (inv_mul_cancel_right ..).symm⟩
  induction s generalizing t with
  | tip v =>
    cases t with
    | add => cases e
    | tip w =>
      obtain ⟨a, ha⟩ := factor (tip.inj e)
      rw [remainder_tip, remainder_tip, ha]
      simp only [← mul_assoc]
      exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.mulRight a)
        (fun b => one (tip (b.val * w))))
  | add v s ih =>
    cases t with
    | tip => cases e
    | add w t =>
      obtain ⟨a, ha⟩ := factor (add.inj e).1
      rw [remainder_add, remainder_add, ih t (add.inj e).2, ha, avg_apply, avg_apply]
      simp only [← mul_assoc]
      exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.mulRight a)
        (fun b => cone (b.val * w) (remainder L.ker (one t))))

private theorem killed {x : Chain G} (h : push L x = 0) : remainder L.ker x = 0 := by
  let _ : Nonempty (Slat G) := ⟨tip 1⟩
  let r := Function.invFun (Slat.map L)
  let A := Finsupp.linearCombination ℚ (fun t => remainder L.ker (one (r t)))
  have he : remainder L.ker x = A (push L x) := by
    rw [expand x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [push_one]
    have eq : A (one (s.map L)) = remainder L.ker (one (r (s.map L))) := by
      simp only [A, one, Finsupp.linearCombination_single, one_smul]
    rw [eq, same L s (r (s.map L)) (Function.invFun_eq ⟨s, rfl⟩).symm]
  rw [he, h, map_zero]

/-- Number of terms per simplex before any cancellation. -/
def price (k : ℕ) : ℕ → ℕ
  | 0 => k
  | n+1 => k * (1 + price k n)

private theorem cost (k : ℕ) (hk : Fintype.card U ≤ k) (s : Slat G) :
    P U (one s) ∈ Degree G (s.len+1) ∧ (P U (one s)).support.card ≤ price k s.len := by
  induction s with
  | tip v =>
    rw [P_single, step]
    exact ⟨avg_degree _ _ (Finsupp.single_mem_supported _ _ rfl),
      (avg_cost ..).trans ((Nat.mul_le_mul hk (one_bound _)).trans (Nat.mul_one k).le)⟩
  | add v s ih =>
    rw [P_single, step, ← P_single, len, price]
    exact ⟨avg_degree _ _ ((Degree G _).sub_mem (Finsupp.single_mem_supported _ _ rfl) ih.1),
      (avg_cost ..).trans (Nat.mul_le_mul hk
        ((sub_bound _ _).trans (Nat.add_le_add (one_bound _) ih.2)))⟩

/-- Uniform in the ambient groups. The image is required to vanish as
a chain. The bound depends only on the kernel, degree and input length. -/
theorem fill (k : ℕ) (hk : Fintype.card L.ker ≤ k) {z : Chain G}
    (hz : z ∈ Cycle G d) (h : push L z = 0) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧ v.support.card ≤ z.support.card * price k d := by
  have hs (s : Slat G) (hh : s ∈ z.support) : s.len = d :=
    ((Finsupp.mem_supported _ _).mp hz.1 hh).1
  refine ⟨N (P L.ker z), N_graded ?_, ?_, (map_bound core _).trans ?_⟩
  · rw [expand z, map_sum]
    refine (Degree G _).sum_mem fun s h' => ?_
    rw [map_smul]
    have h₁ := (cost L.ker k hk s).1
    rw [hs s h'] at h₁
    exact (Degree G _).smul_mem _ h₁
  · have hh := congrArg N (killed L h)
    have desc := through_N (P L.ker) (fun a => ⟨a, P_translate L.ker a⟩)
    have e : N (raw z) = 0 := by rw [← bd_eq]; exact hz.2
    simp only [remainder, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, map_sub, N_eq hz.1, map_zero] at hh
    rw [← desc (raw z), e, map_zero, map_zero, sub_zero, sub_eq_zero] at hh
    rw [bd_N, bd_eq, ← hh]
  · have eq := congrArg (P L.ker) (expand z)
    simp only [map_sum, map_smul] at eq
    rw [eq]
    refine sum_bound _ _ _ fun s h' => (Finset.card_le_card Finsupp.support_smul).trans ?_
    rw [← hs s h']
    exact (cost L.ker k hk s).2


/-- If the image bounds on its own subgroup, lift each vertex separately.
Only the residual cycle needs the kernel prism. -/
theorem lift_fill (k : ℕ) (hk : Fintype.card L.ker ≤ k) {z : Chain G} {b : Chain H}
    (hz : z ∈ Cycle G d) (hb : b ∈ Graded H (d+1)) (e : bd b = push L z)
    (hi : ∀ a ∈ labels b, a ∈ L.range) :
    ∃ v ∈ Graded G (d+1), bd v = z ∧ v.support.card ≤
      (z.support.card + b.support.card * (d+2)) * price k d + b.support.card := by
  let w := N (send (Function.invFun L) b)
  have hw : w ∈ Graded G (d+1) := N_graded (send_degree _ (graded_le hb))
  have sw : w.support.card ≤ b.support.card := (map_bound core _).trans
    (map_bound (Slat.map (Function.invFun L)) b)
  have ew : push L w = b := by
    unfold w
    rw [← N_push]
    change N (send L (send (Function.invFun L) b)) = b
    rw [send_send, send_fixed (L ∘ Function.invFun L) b (fun a ha => Function.invFun_eq (hi a ha)), N_eq hb]
  have hc : z - bd w ∈ Cycle G d :=
    (Cycle G d).sub_mem hz (boundary_le ⟨w, hw, rfl⟩)
  have hm : push L (z - bd w) = 0 := by rw [map_sub, ← bd_push, ew, e, sub_self]
  obtain ⟨v, hv, he, hs⟩ := fill L k hk hc hm
  have bd_size : (bd w).support.card ≤ b.support.card * (d+2) := by
    rw [bd_eq]
    exact (map_bound core _).trans
      ((raw_bound (graded_le hw)).trans (Nat.mul_le_mul_right _ sw))
  refine ⟨v+w, add_mem hv hw, by rw [map_add, he, sub_add_cancel], ?_⟩
  exact (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hs.trans (Nat.mul_le_mul_right _
      ((sub_bound _ _).trans (Nat.add_le_add_left bd_size _)))) sw))

#print axioms fill
#print axioms lift_fill

end WeightProof.KernelPrism
