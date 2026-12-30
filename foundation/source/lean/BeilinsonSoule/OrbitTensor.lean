module

public import BeilinsonSoule.WordTests
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
The valuation test (7) of RATIONAL-FIELDS.md. Given the two representations
and the orders on a triangular system of orbits, construct the invariant
tensors, prove independence and transfer the dimension obstruction.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.OrbitTensor

open TensorProduct

variable {G U V : Type*} [Group G] [Fintype G]
    [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    (a : G →* (U →ₗ[ℚ] U)) (b : G →* (V →ₗ[ℚ] V))

def orbit (f : U) (x : V) : U ⊗[ℚ] V :=
  ∑ g : G, (a g) f ⊗ₜ[ℚ] (b g) x

theorem fixed (h : G) (f : U) (x : V) :
    TensorProduct.map (a h) (b h) (orbit a b f x) = orbit a b f x := by
  unfold orbit
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)
  rw [TensorProduct.map_tmul]
  change ((a h) (a g f) ⊗ₜ[ℚ] (b h) (b g x)) =
    a (h*g) f ⊗ₜ[ℚ] b (h*g) x
  rw [map_mul,map_mul]
  rfl

def visit (v : U →ₗ[ℚ] ℚ) : (U ⊗[ℚ] V) →ₗ[ℚ] V :=
  (TensorProduct.lid ℚ V).toLinearMap.comp (TensorProduct.map v LinearMap.id)

theorem visit_pure (v : U →ₗ[ℚ] ℚ) (u : U) (x : V) :
    visit v (u ⊗ₜ[ℚ] x) = v u • x := by
  rw [visit, LinearMap.comp_apply,TensorProduct.map_tmul]
  rfl

theorem recover (v : U →ₗ[ℚ] ℚ) (f : U) (x : V)
    (hi : v f = 1) (ho : ∀ g : G, g ≠ 1 → v (a g f) = 0) :
    visit v (orbit a b f x) = x := by
  classical
  rw [orbit,map_sum,Finset.sum_eq_single (1:G)]
  · rw [visit_pure, map_one, map_one]
    change v f • x = x
    rw [hi,one_smul]
  · intro g _ hg
    rw [visit_pure,ho g hg,zero_smul]
  · simp

theorem later (v : U →ₗ[ℚ] ℚ) (f : U) (x : V) (ho : ∀ g : G, v (a g f) = 0) :
    visit v (orbit a b f x) = 0 := by
  rw [orbit, map_sum]
  apply Finset.sum_eq_zero
  intro g _
  rw [visit_pure,ho g,zero_smul]

variable (f : ℕ → U) (v : ℕ → U →ₗ[ℚ] ℚ)
    (x : V) (hx : x ≠ 0)
    (hi : ∀ i, v i (f i) = 1)
    (ho : ∀ i (g : G), g ≠ 1 → v i (a g (f i)) = 0)
    (hn : ∀ i j, i < j → ∀ g, v i (a g (f j)) = 0)

include hx hi ho hn in
theorem independent :
    LinearIndependent ℚ (fun i => orbit a b (f i) x) := by
  classical
  rw [linearIndependent_iff']
  intro s c h k hk
  by_contra hc
  let t := s.filter (fun i => c i ≠ 0)
  have kt : k ∈ t := Finset.mem_filter.mpr ⟨hk,hc⟩
  let i := t.min' ⟨k,kt⟩
  have it : i ∈ t := Finset.min'_mem _ _
  obtain ⟨is,ci⟩ := Finset.mem_filter.mp it
  have hv := congrArg (visit (V := V) (v i)) h
  rw [map_sum, map_zero, Finset.sum_eq_single i] at hv
  · rw [map_smul,recover a b _ _ _ (hi i) (ho i)] at hv
    exact (smul_ne_zero ci hx) hv
  · intro j js ji
    rw [map_smul]
    by_cases hj : c j = 0
    · rw [hj,zero_smul]
    have ij : i ≤ j := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨js,hj⟩)
    rw [later a b _ _ _ (hn i j (lt_of_le_of_ne ij (Ne.symm ji))),smul_zero]
  · exact fun h => False.elim (h is)

include hx hi ho hn in
theorem dimension {D : Type*} [AddCommGroup D] [Module ℚ D]
    (p : D →ₗ[ℚ] U ⊗[ℚ] V)
    (lifts : ∀ y, (∀ h : G, TensorProduct.map (a h) (b h) y = y) → ∃ d, p d = y) :
    ¬ Module.Finite ℚ D := by
  intro hD
  choose d hd using (fun i => lifts (orbit a b (f i) x) (fun h => fixed a b h _ _))
  have hi' : LinearIndependent ℚ (p ∘ d) := by
    have e : (p ∘ d) = (fun i => orbit a b (f i) x) := funext hd
    rw [e]
    exact independent a b f v x hx hi ho hn
  have hn' := (LinearIndependent.of_comp p hi').finite
  exact not_finite ℕ

section Averaging

def avg (u : U) : U :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g : G, a g u

theorem avg_fixed (u : U) (h : G) : a h (avg a u) = avg a u := by
  rw [avg,map_smul,map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)
  change a h (a g u) = a (h*g) u
  rw [map_mul]
  rfl

theorem avg_of_fixed (u : U) (h : ∀ g, a g u = u) : avg a u = u := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e : ∑ g : G, a g u = (Fintype.card G : ℚ) • u := by
    simp [h, Nat.cast_smul_eq_nsmul]
  rw [avg,e,smul_smul,inv_mul_cancel₀ hn,one_smul]

theorem descend (p : U →ₗ[ℚ] V) (equiv : ∀ g u, p (a g u) = b g (p u))
    (y : V) (hy : ∀ g, b g y = y) (image : ∃ t, p t = y) :
    ∃ t, p t = y ∧ ∀ g, a g t = t := by
  obtain ⟨t, rfl⟩ := image
  refine ⟨avg a t, ?_, avg_fixed a t⟩
  have e : p (avg a t) = avg b (p t) := by
    simp only [avg,map_smul,map_sum,equiv]
  exact e.trans (avg_of_fixed _ _ hy)

end Averaging

theorem sign_pair (r : U →ₗ[ℚ] U) (s : V →ₗ[ℚ] V) (u : U)
    (hu : r u = -u) (y : V) (hy : s y = -y) :
    TensorProduct.map r s (u ⊗ₜ[ℚ] y) = (u ⊗ₜ[ℚ] y) := by
  rw [TensorProduct.map_tmul,hu,hy,TensorProduct.neg_tmul,TensorProduct.tmul_neg,neg_neg]

theorem sign_injective (u : U) (v0 : U →ₗ[ℚ] ℚ) (hv : v0 u = 1) :
    Function.Injective (fun y : V => u ⊗ₜ[ℚ] y) := by
  intro y z h
  have h' := congrArg (visit (V := V) v0) h
  simpa only [visit_pure,hv,one_smul] using h'

end BeilinsonSoule.OrbitTensor
