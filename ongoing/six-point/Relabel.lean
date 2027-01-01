import Retraction

/-!
# Relabel the vertices of each exterior simplex independently

The local vertex maps need only induce a common map on normalized faces
that occur. The maps on the two input images may either recover the
original tuples or give tuples with a repeated vertex. At least one
image is recovered, so at most one error term remains per input simplex.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.Elimination
open scoped Classical

namespace WeightProof.Relabel

variable {G H : Type} [Group G] [Group H] {d : ℕ} {L J : G →* H}
  {c : ℤ} {z : Chain G} {b : Chain H}

/-- Finite compatibility conditions on the input tuples, exterior
simplices and their faces. Only values on their finite supports matter. -/
def Test (d : ℕ) (L J : G →* H) (c : ℤ) (z : Chain G) (b : Chain H) : Prop :=
  ∃ (r : Slat H → H → G) (f : Slat H → Slat G) (u v : ℚ), u - (c : ℚ)*v ≠ 0 ∧
    (∀ s ∈ b.support, ∀ t ∈ (raw (one s)).support, (t.map (r s)).core = f t.core) ∧
    (∀ s ∈ z.support, (u = 1 ∧ f (s.map L) = s) ∨
      (u = 0 ∧ (entries (f (s.map L))).card ≤ d)) ∧
    (∀ s ∈ z.support, (v = 1 ∧ f (s.map J) = s) ∨
      (v = 0 ∧ (entries (f (s.map J))).card ≤ d))

omit [Group G] [Group H] in
private theorem relabel_one (f : Slat H → Slat G) (t : Slat H) :
    Finsupp.lmapDomain ℚ ℚ f (one t) = one (f t) :=
  Finsupp.mapDomain_single

theorem relabel (hb : b ∈ Graded H (d+1))
    (r : Slat H → H → G) (f : Slat H → Slat G)
    (hf : ∀ s ∈ b.support, ∀ t ∈ (raw (one s)).support, (t.map (r s)).core = f t.core) :
    ∃ w ∈ Graded G (d+1), w.support.card ≤ b.support.card ∧
      bd w = Finsupp.lmapDomain ℚ ℚ f (bd b) := by
  let w := ∑ s ∈ b.support, b s • N (send (r s) (one s))
  refine ⟨w, ?_, ?_, ?_⟩
  · apply (Graded G (d+1)).sum_mem
    intro s hs
    exact (Graded ..).smul_mem _ (N_graded (send_degree _
      (Finsupp.single_mem_supported _ _ ((Finsupp.mem_supported _ _).mp (graded_le hb) hs))))
  · refine (Cone.sum_bound _ _ 1 ?_).trans (Nat.mul_one _).le
    intro s _
    rw [send_one, N_one]
    exact (Finset.card_le_card Finsupp.support_smul).trans (Cone.one_bound _)
  · unfold w
    conv_rhs => rw [expand b]
    rw [map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [map_smul, map_smul, map_smul, bd_N, bd_eq, raw_send, bd_eq, expand (raw (one s))]
    simp only [map_sum, map_smul]
    apply congrArg (fun x : Chain G => b s • x)
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [send_one, N_one, N_one, relabel_one, hf s hs t ht]

private def repeated (G : Type) (d : ℕ) : Submodule ℚ (Chain G) :=
  Finsupp.supported ℚ ℚ {s : Slat G | (entries s).card ≤ d}

private def errorMap (L J : G →* H) (c : ℤ) (f : Slat H → Slat G) (u v : ℚ) :
    Chain G →ₗ[ℚ] Chain G :=
  (u - (c : ℚ)*v) • LinearMap.id -
    Finsupp.lmapDomain ℚ ℚ f ∘ₗ (push L - (c : ℚ) • push J)

private theorem error_one (f : Slat H → Slat G) (u v : ℚ) (hn : u - (c : ℚ)*v ≠ 0)
    (s : Slat G)
    (hl : (u = 1 ∧ f (s.map L) = s) ∨ (u = 0 ∧ (entries (f (s.map L))).card ≤ d))
    (hj : (v = 1 ∧ f (s.map J) = s) ∨ (v = 0 ∧ (entries (f (s.map J))).card ≤ d)) :
    errorMap L J c f u v (one s) ∈ repeated G d ∧
      (errorMap L J c f u v (one s)).support.card ≤ 1 := by
  simp only [errorMap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.comp_apply, push_one, map_sub, map_smul, relabel_one, sub_smul, mul_smul]
  rcases hl with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ <;> rcases hj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
  · simp [one_smul, hl, hj]
  · rw [one_smul, zero_smul, smul_zero, sub_zero, hl, sub_sub_cancel]
    exact ⟨(repeated G d).smul_mem _ (Finsupp.single_mem_supported _ _ hj),
      (Finset.card_le_card Finsupp.support_smul).trans (Cone.one_bound _)⟩
  · rw [zero_smul, one_smul, hj, sub_sub_sub_cancel_right, zero_sub, Finsupp.support_neg]
    exact ⟨(repeated G d).neg_mem (Finsupp.single_mem_supported _ _ hl), Cone.one_bound _⟩
  · exact (hn (by rw [mul_zero, sub_zero])).elim

/-- Relabeling costs at most one simplex per exterior simplex. The
remaining cycle has support at most that of `z`, all on repeated tuples. -/
theorem sharp (hz : z ∈ Cycle G d) (hb : b ∈ Graded H (d+1))
    (eb : bd b = push L z - (c : ℚ) • push J z) (ht : Test d L J c z b) :
    Filled d (b.support.card + z.support.card * Degenerate.price d) z := by
  obtain ⟨r, f, u, v, hn, hf, hl, hj⟩ := ht
  obtain ⟨w, hw, cw, ew⟩ := relabel hb r f hf
  let D := errorMap L J c f u v
  let q := u - (c : ℚ)*v
  have hw' : D z = q • z - bd w := by
    rw [ew, eb]
    rfl
  have hcycle : D z ∈ Cycle G d := by
    rw [hw']
    exact (Cycle G d).sub_mem ((Cycle G d).smul_mem _ hz) (boundary_le ⟨_, hw, rfl⟩)
  have col (s : Slat G) (hs : s ∈ z.support) :
      D (one s) ∈ repeated G d ∧ (D (one s)).support.card ≤ 1 :=
    error_one f u v hn s (hl s hs) (hj s hs)
  have ht : D z ∈ repeated G d ∧ (D z).support.card ≤ z.support.card := by
    have e := congrArg D (expand z)
    simp only [map_sum, map_smul] at e
    rw [e]
    exact ⟨(repeated G d).sum_mem fun s hs => (repeated G d).smul_mem _ (col s hs).1,
      (Cone.sum_bound _ _ 1 (fun s hs =>
        (Finset.card_le_card Finsupp.support_smul).trans (col s hs).2)).trans (Nat.mul_one _).le⟩
  obtain ⟨y, hy, ey, cy⟩ := Degenerate.fill hcycle
    (fun _ hs => (Finsupp.mem_supported _ _).mp ht.1 hs)
  refine ⟨q⁻¹ • (w+y), (Graded ..).smul_mem _ ((Graded ..).add_mem hw hy), ?_, ?_⟩
  · rw [map_smul, map_add, ey, hw', add_sub_cancel, inv_smul_smul₀ hn]
  exact (Finset.card_le_card Finsupp.support_smul).trans
    ((Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add cw (cy.trans (Nat.mul_le_mul_right _ ht.2)))))

#print axioms relabel
#print axioms sharp

end WeightProof.Relabel
