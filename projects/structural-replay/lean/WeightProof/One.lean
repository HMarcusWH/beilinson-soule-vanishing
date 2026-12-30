module

public import WeightProof.Abelian
public import WeightProof.Reduced
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Stable.Model

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof

/-!
Rational K-theory is taken here in the stable primitive model.
For degrees at least two, the determinant lands in the primitive
homology of an abelian group, so the top exterior coefficient vanishes.
-/

open Spectral

theorem Reduced.Short.zero_of_eigen {K : Type} [AddCommGroup K] [Module ℚ K]
    {ψ : K →ₗ[ℚ] K} {r j : ℕ} {x : K} (h : Reduced.Short ψ r x)
    (out : j < 2 ∨ r < j) (e : ψ x = (2:ℚ)^j • x) : x = 0 := by
  induction r generalizing x with
  | zero =>
    exact (h.mem (S := ⊥) (by intro i hi le; omega))
  | succ r ih =>
    by_cases hr : r = 0
    · exact (h.mem (S := ⊥) (by intro i hi le; omega))
    have ev : ψ (op ψ (r+1) x) = (2:ℚ)^j • op ψ (r+1) x := by
      change ψ (ψ x - (2:ℚ)^(r+1) • x) = (2:ℚ)^j • (ψ x - (2:ℚ)^(r+1) • x)
      rw [map_sub, map_smul, e, map_smul, e, smul_sub, smul_comm ((2:ℚ)^(r+1))]
    have h0 := ih (Reduced.step h) (by omega) ev
    change ψ x - (2:ℚ)^(r+1) • x = 0 at h0
    rw [e, ← sub_smul] at h0
    have ne : (2:ℚ)^j - 2^(r+1) ≠ 0 :=
      sub_ne_zero.mpr ((pow_right_strictMono₀ (show (1:ℚ) < 2 by decide)).injective.ne
        (by omega))
    rw [← inv_smul_smul₀ ne x, h0, smul_zero]

variable {R : Type} [CommRing R] {d n : ℕ}

theorem top_card (n : ℕ) : Fintype.card (Set.powersetCard (Fin n) n) = 1 := by
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.choose_self]

theorem rank_one_zero (hd : 2 ≤ d) (x : Stable.Stage R d 1) : x = 0 := by
  let _ : CommGroup (SquareGL R 1) :=
    { (inferInstance : Group (SquareGL R 1)) with
      mul_comm := fun a b => by
        apply Units.ext
        change a.val * b.val = b.val * a.val
        ext i j
        rw [Subsingleton.elim i (0:Fin 1), Subsingleton.elim j (0:Fin 1)]
        simp [Matrix.mul_apply, mul_comm] }
  exact abelian_zero hd x

theorem top_zero (hd : 2 ≤ d)
    (x : Stable.Stage R d (Fintype.card (Set.powersetCard (Fin n) n))) :
    x = 0 := by
  revert x
  rw [top_card]
  exact rank_one_zero hd

open PolyRep

variable [Algebra ℚ R]

theorem short_law (hd : 2 ≤ d) (x : Stable.Stage R d n) :
    Reduced.Short (Stable.adams R d) n (Stable.ι n x) := by
  obtain ⟨E, hE⟩ := Stable.linearize x
  rw [← Stable.test_std, ← hE]
  apply Reduced.tangent E hE.leib
  · rw [coeff_lambda, hE, Stable.test, LinearMap.comp_apply,
      top_zero (n := n) hd (pfwd d ((lambda n n).gl R) x), map_zero]
  · intro m ρ
    rw [hE, Stable.test, LinearMap.comp_apply, Stable.adams_ι, hE.adams]

theorem eigen_range (hd : 2 ≤ d) (x : Stable.Stage R d n) (j : ℕ)
    (hne : Stable.ι n x ≠ 0)
    (he : Stable.adams R d (Stable.ι n x) = (2:ℚ)^j • Stable.ι n x) :
    2 ≤ j ∧ j ≤ n := by
  by_contra h
  exact hne ((short_law hd x).zero_of_eigen (by omega) he)

theorem low_weights (R : Type) [CommRing R] [Algebra ℚ R] (hd : 2 ≤ d)
    {j : ℕ} (hj : j < 2) :
    (Stable.object R d).motivic j = ⊥ := by
  apply eq_bot_iff.mpr
  change ∀ ⦃z : Stable.K R d⦄, Stable.adams R d z - (2:ℚ)^j • z = 0 → z = 0
  intro z hz
  obtain ⟨n, _, x, rfl⟩ := Stable.cover 0 z
  exact (short_law hd x).zero_of_eigen (.inl hj) (sub_eq_zero.mp hz)

/-- The weight-one case in all degrees required by rational Beilinson–Soulé. -/
theorem weight_one (R : Type) [CommRing R] [Algebra ℚ R] (d : ℕ) (hd : 2 ≤ d) :
    (Stable.object R d).motivic 1 = ⊥ := low_weights R hd (by decide)

end WeightProof
