import CoefficientDouble

/-!
The remaining spectral problem has matched inputs of rank strictly larger than the degree.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Horn

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open WeightProof.ConfigK

variable {a b : ListAt F n (d+1)} {u : Fin (d+2) → Single F n}

theorem built_spectrum (hd : 1 ≤ d) (hu : ∀ i, Carries a b i (u i))
    (h : Built (normalized u) F (d+2) (normalized u).subtype) :
    Spectral a b :=
  ⟨u,hu,fun K _ _ => fun _ _ _ hx => TraceWords.integral_eigen
    (Coefficients.double_built K (all_faces hu) (by omega) h) hx⟩

theorem degree_spectrum (hd : 1 ≤ d) (hp : Paired a b) (hn : n ≤ d+1) :
    Spectral a b := by
  choose v hv using hp
  have he : ∀ i, Carries a b i (v i) := hv
  exact built_spectrum hd he (Built.lower _ (by omega))

theorem all_cutoff [IsAlgClosed F] (hd : 1 ≤ d) (ha : Vanishes Twin.Qbar q (d+1))
    (hp : Paired a b) (hf : Fails q ⟨n,a,b⟩) : d+2 ≤ n := by
  by_contra! hh
  obtain ⟨U,ht,hu⟩ := spectral_iff.mp (degree_spectrum hd hp (by omega))
  exact unbounded ha ht hf hu

def SpectralRange (F : Type) [Field F] (q d : ℕ) : Prop :=
  ∀ (u : Pair F (d+1)), d+2 ≤ u.dim → Paired u.a u.b → ¬ Spectral u.a u.b →
    SpectralOutput (row (sieve u q (d+1)).a) (row (sieve u q (d+1)).b)

theorem range_iff [IsAlgClosed F] (hd : 1 ≤ d) (hne : d+1 ≠ q)
    (ha : Vanishes Twin.Qbar q (d+1)) :
    SpectralRange F q d ↔ Vanishes F q (d+1) := by
  rw [← large_iff ha]
  refine ⟨fun h u _ hp => ?_,fun h u hn hp _ => Or.inl (relax (h u (by omega) hp))⟩
  by_contra hb
  have hi : d+2 ≤ u.dim := all_cutoff hd ha hp hb
  have hc : Pure (chain u) := matched_pure (paired_matched hp)
  have he : ¬ Spectral u.a u.b := by
    intro hs
    obtain ⟨U,ht,hU⟩ := spectral_iff.mp hs
    exact unbounded ha ht hb hU
  exact hb ((spectral_output_iff hd hne ha (sieve_pure hc _ _) (sieve_eigen hp q)).mp (h u hi hp he))

def RemainingRanks : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k → ∀ q, 2 ≤ q →
    SpectralRange (AlgebraicClosure k) q (2*q-1)

theorem remaining_ranks_iff : BeilinsonSoule ↔ Arithmetic ∧ RemainingRanks := by
  rw [large_test_iff]
  apply and_congr_right
  intro hg
  have he (E : Type) [Field E] [IsAlgClosed E] (q : ℕ) (hq : 2 ≤ q) :
      Large E q (2*q-1) ↔ SpectralRange E q (2*q-1) := by
    have ha : Vanishes Twin.Qbar q (2*q-1+1) := by
      rw [Nat.sub_add_cancel (by omega)]
      exact hg q hq
    rw [large_iff ha,range_iff (by omega) (by omega) ha]
  exact ⟨fun h k _ hk q hq => (he _ q hq).mp (h k hk q hq),
    fun h k _ hk q hq => (he _ q hq).mpr (h k hk q hq)⟩

#print axioms built_spectrum
#print axioms degree_spectrum
#print axioms all_cutoff
#print axioms range_iff
#print axioms remaining_ranks_iff

end WeightProof.Horn
