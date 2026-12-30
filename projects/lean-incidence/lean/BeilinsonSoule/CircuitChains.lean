module

public import BeilinsonSoule.Circuit
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
The integral and rational chain statements. The quotient by the
explicit integral boundary matrix is itself used as a coefficient
group in the cochain theorem. Only the stated support and incidence
conditions are inputs.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Circuit

theorem twice_grad {G : Type*} [AddCommGroup G] (f : ℕ → G) (hf : Closed f)
    (e : ℕ) (he : e < 540) : f e + f e = grad (fun v => path f v + path f v) e := by
  have hh : (2 : ℤ) • reduced f e = 0 := by
    rw [form f hf e he, model, Finset.smul_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [smul_comm, torsion f hf, smul_zero]
  rw [two_smul, reduced, grad] at hh
  unfold grad
  calc
    _ = (path f (dst e) + path f (dst e) - (path f (src e) + path f (src e))) + ((f e - (path f (dst e) - path f (src e))) +
            (f e - (path f (dst e) - path f (src e)))) := by abel
    _ = _ := by rw [hh, add_zero]

namespace Chains

abbrev C (R : Type*) [CommRing R] := ℕ →₀ R
abbrev F (R : Type*) [CommRing R] := Fin 1080 →₀ R

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

def b (R : Type*) [CommRing R] (i : ℕ) : C R := Finsupp.single i 1

def ev (p : ℕ → M) : C R →ₗ[R] M := Finsupp.linearCombination R p

@[simp] theorem eval (p : ℕ → M) (i : ℕ) : ev p (b R i) = p i := by
  rw [ev, b, Finsupp.linearCombination_single, one_smul]

def d₁ (R : Type*) [CommRing R] : C R →ₗ[R] C R := ev (grad (b R))

def d₂ (R : Type*) [CommRing R] : F R →ₗ[R] C R :=
  Finsupp.linearCombination R (fun i : Fin 1080 => rel (b R) i.val)

def Over (u : C R) := ∀ i ∈ u.support, i < 540

theorem on_edge (i : ℕ) : d₁ R (b R i) = b R (dst i) - b R (src i) :=
  eval (grad (b R)) i

theorem on_face (t : Fin 1080) :
    d₂ R (Finsupp.single t 1) = rel (b R) t.val := by
  rw [d₂, Finsupp.linearCombination_single, one_smul]

theorem square (v : F R) : d₁ R (d₂ R v) = 0 := by
  rw [d₂, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  have h : d₁ R (rel (b R) i.val) = 0 := by
    simp only [rel, map_sub, map_add, on_edge]
    exact grad_rel (b R) i.val i.isLt
  rw [h, smul_zero]

def B (R : Type*) [CommRing R] := LinearMap.range (d₂ R)

def label (R : Type*) [CommRing R] (e : ℕ) : (C R ⧸ B R) := (B R).mkQ (b R e)

theorem closed_label : Closed (label R) := by
  intro i hi
  unfold rel label
  rw [← map_add, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨Finsupp.single ⟨i, hi⟩ 1, on_face _⟩

theorem expand (u : C R) : ∑ i ∈ u.support, u i • b R i = u := by
  have h : ∀ i, u i • b R i = Finsupp.single i (u i) := by
    intro i
    simp [b, smul_eq_mul]
  simp only [h]
  exact Finsupp.sum_single u

theorem edge_sum (u : C R) (hu : Over u) (L D : C R →ₗ[R] M)
    (h : ∀ i < 540, L (b R i) = D (b R i)) : L u = D u := by
  calc
    _ = L (∑ i ∈ u.support, u i • b R i) := congrArg L (expand u).symm
    _ = D (∑ i ∈ u.support, u i • b R i) := by
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul, map_smul, h i (hu i hi)]
    _ = D u := by rw [expand]

/-- Every cycle doubles to a boundary, over any commutative coefficient ring. -/
theorem fill_twice (u : C R) (hu : Over u) (hc : d₁ R u = 0) : ∃ v, d₂ R v = u + u := by
  let L := (B R).mkQ
  let p := fun i => path (label R) i + path (label R) i
  have h : (L + L) u = ((ev p).comp (d₁ R)) u := by
    apply edge_sum u hu
    intro i hi
    rw [LinearMap.comp_apply, on_edge, map_sub, eval, eval, LinearMap.add_apply]
    exact twice_grad (label R) closed_label i hi
  have he : (B R).mkQ (u + u) = 0 := by
    rw [map_add]
    change (L+L) u = 0
    rw [h, LinearMap.comp_apply, hc, map_zero]
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he

theorem fill (u : C ℚ) (hu : Over u) (hc : d₁ ℚ u = 0) : ∃ v, d₂ ℚ v = u := by
  obtain ⟨v, h⟩ := fill_twice u hu hc
  refine ⟨(2 : ℚ)⁻¹ • v, ?_⟩
  rw [map_smul, h, ← two_smul ℚ, inv_smul_smul₀ (by decide : (2 : ℚ) ≠ 0)]

end Chains
end BeilinsonSoule.Circuit
