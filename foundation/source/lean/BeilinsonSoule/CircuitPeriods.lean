module

public import BeilinsonSoule.CircuitChains
public import Mathlib.Algebra.Module.BigOperators

/-!
Seven integral periods detect all classes. Each coordinate has a
representative fundamental circuit, with Kronecker pairings before
reducing modulo two.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Circuit.Chains

abbrev Z := C ℤ

def loop (i : Fin 7) := values (b ℤ) i
def period (j : Fin 7) : Z →ₗ[ℤ] ℤ := ev (fun e => coeff e j)

theorem map_path {M : Type*} [AddCommGroup M] (L : Z →ₗ[ℤ] M) (v : ℕ) :
    L (path (b ℤ) v) = path (fun e => L (b ℤ e)) v := by
  unfold path
  split_ifs <;> simp

theorem on_loop {M : Type*} [AddCommGroup M] (L : Z →ₗ[ℤ] M) (i : Fin 7) :
    L (loop i) = values (fun e => L (b ℤ e)) i := by
  simp only [loop, values, reduced, grad, map_sub, map_path]

theorem loop_cycle (i : Fin 7) : d₁ ℤ (loop i) = 0 := by
  rw [on_loop]
  let f := fun e => d₁ ℤ (b ℤ e)
  have ex : Exact f := ⟨b ℤ, fun e _ => on_edge e⟩
  have hf : Closed f := by
    rw [show f = grad (b ℤ) from funext (fun e => on_edge e)]
    exact grad_rel (b ℤ)
  exact (exact_iff f hf).mp ex i

theorem loop_support (i : Fin 7) : Over (loop i) := by
  intro e he
  by_contra hn
  have outside : ∀ t < 540, (b ℤ t) e = 0 := by
    intro t ht
    exact Finsupp.single_eq_of_ne (by omega)
  have tail : ∀ v < 40, path (b ℤ) v e = 0 := by
    intro v hv
    unfold path
    split_ifs <;> simp only [Finsupp.zero_apply, Finsupp.add_apply,
      outside 0 (by decide), outside 1 (by decide), outside (v-1) (by omega), add_zero]
  obtain ⟨u, v⟩ := bounds ⟨39+i.val, by omega⟩
  apply Finsupp.mem_support_iff.mp he
  unfold loop values reduced grad
  rw [Finsupp.sub_apply, Finsupp.sub_apply, outside _ (by omega), tail _ u, tail _ v]
  simp

theorem pairing (i j : Fin 7) : period j (loop i) = if j = i then 1 else 0 := by
  rw [on_loop]
  have h : ∀ e < 39, period j (b ℤ e) = grad (fun _ => (0 : ℤ)) e := by
    intro e he
    have hc : coeff e j = 0 := (tree ⟨e, he⟩).2.2 j
    simp [period, grad, hc]
  have hh := path_of_exact (fun e => period j (b ℤ e)) (fun _ => 0) h
  obtain ⟨u, v⟩ := bounds ⟨39+i.val, by omega⟩
  unfold values reduced grad
  rw [hh _ u, hh _ v]
  simp [period, seeds]

theorem periods_even (v : F ℤ) (j : Fin 7) : (2 : ℤ) ∣ period j (d₂ ℤ v) := by
  rw [d₂, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  apply Finset.dvd_sum
  intro i _
  rw [map_smul, smul_eq_mul]
  apply dvd_mul_of_dvd_right
  have h : period j (rel (b ℤ) i.val) = residue i.val j := by
    simp [period, rel, residue]
  rw [h]
  exact Int.dvd_of_emod_eq_zero (evenSteps i j)

theorem label_values (j : Fin 7) :
    values (label ℤ) j = (B ℤ).mkQ (loop j) := (on_loop (B ℤ).mkQ j).symm

/-- The seven periods, multiplied by the projected loops, recover the class. -/
theorem classify (u : Z) (hu : Over u) (hc : d₁ ℤ u = 0) :
    (B ℤ).mkQ u = ∑ j : Fin 7, period j u • (B ℤ).mkQ (loop j) := by
  let L := (B ℤ).mkQ
  let P := (ev (path (label ℤ))).comp (d₁ ℤ)
  have h : L u - P u = ∑ j : Fin 7, period j u • L (loop j) := by
    conv_lhs => rw [← expand u, map_sum, map_sum, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ e ∈ u.support, u e • model (values (label ℤ)) e := by
        apply Finset.sum_congr rfl
        intro e he
        rw [← form (label ℤ) closed_label e (hu e he), map_smul, map_smul, ← smul_sub]
        simp only [P, LinearMap.comp_apply, on_edge, map_sub, eval, reduced, grad]
        rfl
      _ = ∑ e ∈ u.support, ∑ j : Fin 7, (u e * coeff e j) • L (loop j) := by
        simp only [model, Finset.smul_sum, label_values, mul_smul, L]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_smul]
        simp only [period, ev, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
  have hz : P u = 0 := by simp [P, hc]
  rw [hz, sub_zero] at h
  exact h

theorem boundary_iff (u : Z) (hu : Over u) (hc : d₁ ℤ u = 0) :
    (∃ v, d₂ ℤ v = u) ↔ ∀ j, (2 : ℤ) ∣ period j u := by
  constructor
  · rintro ⟨v, rfl⟩
    exact periods_even v
  · intro h
    change u ∈ B ℤ
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, classify u hu hc]
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨k, hk⟩ := h j
    rw [hk, mul_comm, mul_smul, ← label_values, torsion _ closed_label j, smul_zero]

theorem sharp (i : Fin 7) : ¬∃ v, d₂ ℤ v = loop i := by
  intro h
  have e := (boundary_iff _ (loop_support i) (loop_cycle i)).mp h i
  simp only [pairing, ↓reduceIte] at e
  exact (by decide : ¬ (2 : ℤ) ∣ 1) e

theorem realize (a : Fin 7 → ℤ) :
    ∃ u : Z, Over u ∧ d₁ ℤ u = 0 ∧ ∀ j, period j u = a j := by
  refine ⟨∑ i, a i • loop i, ?_, ?_, ?_⟩
  · intro e he
    by_contra hn
    have h : ∀ i, loop i e = 0 := by
      intro i
      by_contra h
      exact hn (loop_support _ _ (Finsupp.mem_support_iff.mpr h))
    apply Finsupp.mem_support_iff.mp he
    simp [Finsupp.finsetSum_apply, h]
  · simp [map_sum, map_smul, loop_cycle]
  · intro j
    simp [map_sum, map_smul, pairing]

end BeilinsonSoule.Circuit.Chains
