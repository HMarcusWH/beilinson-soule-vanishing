import HornAlphabet

/-!
Equivalent tests using only the spectra of words in finite alphabets.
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
def SpectralOutput (a b : Disc F (d+1)) : Prop :=
  Relaxed a b ∨
    ∃ (k : ℕ) (u : Disc F (d+1)) (n : ℕ) (x y : ListAt F n (d+1)),
      0 < k ∧ row x = u * a^k ∧ row y = u * b^k ∧ Spectral x y

theorem spectral_output_iff [IsAlgClosed F] {a b : Disc F (d+1)} (hd : 1 ≤ d) (hne : d+1 ≠ q)
    (ha : Vanishes Twin.Qbar q (d+1)) (h : Pure (letter a - letter b))
    (he : onResidue F (d+1) ((output F _).mkQ (letter a - letter b)) =
      (2:ℚ)^q • (output F _).mkQ (letter a - letter b)) :
    SpectralOutput a b ↔ Possible a b := by
  refine ⟨?_,fun hp => Or.inl (relax hp)⟩
  rintro (hr | ⟨k,u,n,x,y,hk,hx,hy,hs⟩)
  · exact (relaxed_iff hd hne h he).mp hr
  obtain ⟨U,ht,hb⟩ := spectral_iff.mp hs
  by_contra hf
  exact unbounded ha ht (survives_step h hf he hk hx hy) hb

def SpectralTest (F : Type) [Field F] (q d : ℕ) : Prop :=
  ∀ (u : Pair F (d+1)), d+1 ≤ u.dim → Paired u.a u.b → ¬ Spectral u.a u.b →
    SpectralOutput (row (sieve u q (d+1)).a) (row (sieve u q (d+1)).b)

theorem test_spectrum_iff [IsAlgClosed F] (hd : 1 ≤ d) (hne : d+1 ≠ q)
    (ha : Vanishes Twin.Qbar q (d+1)) :
    SpectralTest F q d ↔ Vanishes F q (d+1) := by
  rw [← large_iff ha]
  refine ⟨fun h u hn hp => ?_,fun h u hn hp _ => Or.inl (relax (h u hn hp))⟩
  by_contra hb
  have hc : Pure (chain u) := matched_pure (paired_matched hp)
  have he : ¬ Spectral u.a u.b := by
    intro hs
    obtain ⟨U,ht,hU⟩ := spectral_iff.mp hs
    exact unbounded ha ht hb hU
  exact hb ((spectral_output_iff hd hne ha (sieve_pure hc _ _) (sieve_eigen hp q)).mp (h u hn hp he))

def ShortWords : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k → ∀ q, 2 ≤ q →
    SpectralTest (AlgebraicClosure k) q (2*q-1)

theorem short_iff : BeilinsonSoule ↔ Arithmetic ∧ ShortWords := by
  rw [large_test_iff]
  apply and_congr_right
  intro hg
  have he (E : Type) [Field E] [IsAlgClosed E] (q : ℕ) (hq : 2 ≤ q) :
      Large E q (2*q-1) ↔ SpectralTest E q (2*q-1) := by
    have ha : Vanishes Twin.Qbar q (2*q-1+1) := by
      rw [Nat.sub_add_cancel (by omega)]
      exact hg q hq
    rw [large_iff ha,test_spectrum_iff (by omega) (by omega) ha]
  exact ⟨fun h k _ hk q hq => (he _ q hq).mp (h k hk q hq),
    fun h k _ hk q hq => (he _ q hq).mpr (h k hk q hq)⟩

#print axioms spectral_output_iff
#print axioms test_spectrum_iff
#print axioms short_iff

end WeightProof.Horn
