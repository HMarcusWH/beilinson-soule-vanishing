module

public import WeightProof.Characters
public import WeightProof.AllFields
import Mathlib.Algebra.Category.Grp.Injective

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof.Modular


/-!
Extending the character calculation to all fields. The graph extension
and linearization are adapted from OAI...Stable.Stable, commit
0364b3e06d1c3b91010358658966a9ae79491f15 (Apache 2.0).
-/

open PolyRep Stable

variable {F : Type} [Field F] {m n k d : ℕ}

theorem test_equal {ρ : PolyRep n m} {σ : PolyRep n k}
    (h : ρ.char = σ.char) (x : Stage F d n) :
    test ρ x = test σ x := by
  have := congrFun h 1
  rw [char_one, char_one, Nat.cast_inj] at this
  subst k
  exact congrArg (ι m) (Subtype.ext (DFunLike.congr_fun (fwd_char h d) x.val))

theorem test_add (ρ : PolyRep n m) (σ : PolyRep n k) (x : Stage F d n) :
    test (ρ.sum σ) x = test ρ x + test σ x := by
  have eq : (ρ.sum σ).gl F = Integral.join (ρ.gl F) (σ.gl F) :=
    MonoidHom.ext fun g => gl_sum ρ σ g
  simp only [test,LinearMap.comp_apply,eq]
  exact Integral.value_join _ _ x

theorem graph_extension {A B : Type}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (S : Set (A × B)) (nonempty : S.Nonempty)
    (closed : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S)
    (graph : ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u.2 = v.2) :
    ∃ E : A →ₗ[ℚ] B, ∀ u ∈ S, E u.1 = u.2 := by
  obtain ⟨x, hx⟩ := nonempty
  let H : AddSubgroup (A × B) := {
    carrier := {z | ∃ u ∈ S, ∃ v ∈ S, u - v = z}
    zero_mem' := ⟨x,hx,x,hx,sub_self x⟩
    add_mem' := by
      rintro _ _ ⟨u,hu,v,hv,rfl⟩ ⟨a,ha,b,hb,rfl⟩
      exact ⟨_, closed _ hu _ ha, _, closed _ hv _ hb, add_sub_add_comm ..⟩
    neg_mem' := by
      rintro _ ⟨u,hu,v,hv,rfl⟩
      exact ⟨v,hv,u,hu,(neg_sub ..).symm⟩ }
  let f := H.subtype.toIntLinearMap
  let p := LinearMap.fst ℤ A B ∘ₗ f
  have hinj : Function.Injective p := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, u,hu,v,hv,rfl⟩ h
    have e : u.1 = v.1 := sub_eq_zero.mp h
    exact Subtype.ext (sub_eq_zero.mpr (Prod.ext e (graph u hu v hv e)))
  let : DivisibleBy B ℤ :=
    { div := fun a n => (n:ℚ)⁻¹ • a
      div_zero := by simp
      div_cancel := fun {n} a hn => by
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_inv_smul₀]
        exact_mod_cast hn }
  have := (Module.Baer.of_divisible B).injective
  obtain ⟨E, hE⟩ := Module.Injective.out p hinj (LinearMap.snd ℤ A B ∘ₗ f)
  refine ⟨{ E with map_smul' := map_rat_smul E }, ?_⟩
  exact fun u hu => hE ⟨u, _, closed u hu x hx, x, hx, add_sub_cancel_right ..⟩

theorem over_field (x : Stage F d n) : ∃ E, Linearizes x E := by
  let S : Set (Fun n × K F d) :=
    {u | ∃ m, ∃ ρ : PolyRep n m, u = (ρ.char, test ρ x)}
  have h₁ : S.Nonempty := ⟨_, n, std n, rfl⟩
  have h₂ : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S := by
    rintro _ ⟨_,ρ,rfl⟩ _ ⟨_,σ,rfl⟩
    exact ⟨_, ρ.sum σ, by rw [char_sum, test_add]; rfl⟩
  obtain ⟨E,hE⟩ := graph_extension S h₁ h₂ (by
    rintro _ ⟨_,ρ,rfl⟩ _ ⟨_,σ,rfl⟩ h
    exact test_equal h x)
  exact ⟨E, fun ρ => hE _ ⟨_,ρ,rfl⟩⟩


open Spectral

theorem short_law (hd : 2 ≤ d) (x : Stable.Stage F d n) :
    Reduced.Short (Integral.psi F d) n (Stable.ι n x) := by
  obtain ⟨E, hE⟩ := over_field x
  rw [← Stable.test_std, ← hE]
  apply Reduced.tangent E hE.leib
  · rw [coeff_lambda, hE, Stable.test, LinearMap.comp_apply,
      top_zero (n := n) hd (pfwd d ((lambda n n).gl F) x), map_zero]
  · intro m ρ
    rw [hE, Stable.test, LinearMap.comp_apply, Integral.psi_ι, hE.adams]

theorem eigen_range (hd : 2 ≤ d) (x : Stable.Stage F d n) (j : ℕ)
    (hne : Stable.ι n x ≠ 0)
    (he : Integral.psi F d (Stable.ι n x) = (2:ℚ)^j • Stable.ι n x) :
    2 ≤ j ∧ j ≤ n := by
  by_contra h
  exact hne ((short_law hd x).zero_of_eigen (by omega) he)


theorem low (F : Type) [Field F] (hd : 2 ≤ d) {j : ℕ} (hj : j < 2) :
    Vanishes F j d := by
  apply eq_bot_iff.mpr
  change ∀ ⦃z : Stable.K F d⦄, Integral.psi F d z - (2:ℚ)^j • z = 0 → z = 0
  intro z hz
  obtain ⟨n, _, x, rfl⟩ := Stable.cover 0 z
  exact (short_law hd x).zero_of_eigen (.inl hj) (sub_eq_zero.mp hz)

end WeightProof.Modular

namespace WeightProof

/-- Weight one in all characteristics in the stable primitive model. -/
theorem weight_one_field (F : Type) [Field F] (d : ℕ) (hd : 2 ≤ d) :
    Vanishes F 1 d :=
  Modular.low F hd (by decide)

/-- Only weights at least two remain in the universal vanishing statement. -/
theorem weights_ge_two_iff :
    BeilinsonSoule ↔
      ∀ (F : Type) [Field F] (q d : ℕ), 2 ≤ q → 2*q ≤ d → Vanishes F q d := by
  constructor
  · intro h F _ q d hq hd
    exact h F q d (by omega) hd
  · intro h F _ q d hq hd
    by_cases hq' : 2 ≤ q
    · exact h F q d hq' hd
    · have eq : q = 1 := by omega
      subst q
      exact weight_one_field F d (by omega)

end WeightProof
