import BasesGearStage

/-!
An algebraic extension of eventual evaluation. No boundedness of the sequence is required.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Bases

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


structure EndValue where
  atEnd : (ℕ → ℚ) →ₗ[ℚ] ℚ
  same (f : ℕ → ℚ) (c : ℚ) (t : ℕ) (h : ∀ n ≥ t, f n = c) : atEnd f = c

theorem end_exists : Nonempty EndValue := by
  let S : Set ((ℕ → ℚ) × ℚ) := {u | ∃ t, ∀ n ≥ t, u.1 n = u.2}
  have hz : (0 : (ℕ → ℚ) × ℚ) ∈ S := ⟨0,fun _ _ => rfl⟩
  have hadd : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S := by
    rintro u ⟨s,hs⟩ v ⟨t,ht⟩
    exact ⟨max s t,fun n hn =>
      congrArg₂ (· + ·) (hs n (le_trans (le_max_left _ _) hn))
        (ht n (le_trans (le_max_right _ _) hn))⟩
  have graph : ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u.2 = v.2 := by
    rintro u ⟨s,hs⟩ v ⟨t,ht⟩ he
    exact (hs _ (le_max_left s t)).symm.trans
      ((congrFun he _).trans (ht _ (le_max_right s t)))
  obtain ⟨f,h⟩ := graph_extension S ⟨0,hz⟩ hadd graph
  exact ⟨f,fun u c t ht => h (u,c) ⟨t,ht⟩⟩

theorem atEnd_same (e : EndValue) (f g : ℕ → ℚ) (t : ℕ) (h : ∀ n ≥ t, f n = g n) :
    e.atEnd f = e.atEnd g := by
  rw [← sub_eq_zero,← map_sub]
  exact e.same _ _ t (fun n hn => sub_eq_zero.mpr (h n hn))

abbrev EndMap (F : Type) [Field F] (p : ℕ) := ∀ n, List (Equipment F n p) → ℚ

def NaturalEnd (v : EndMap F p) :=
  ∀ n a L, v n (L.map (· * a)) = v n L

def glimpse (v : EndMap F p) {n : ℕ} (K : List (Equipment F n p)) (m : ℕ) :=
  if h : n ≤ m then mix (gears F m p) (v m) (K.map (raiseGear F p h)) else 0

theorem glimpse_same (v : EndMap F p) (hv : NaturalEnd v) (e : EndValue)
    {K : List (Equipment F n p)} {L : List (Equipment F m p)} (hk : K.length = d+1)
    (hl : L.length = d+1) (he : display d (bundle F n p) K = display d (bundle F m p) L) :
    e.atEnd (glimpse v K) = e.atEnd (glimpse v L) := by
  obtain ⟨t,ht⟩ := display_eventually he
  refine atEnd_same e _ _ (t+n+m) (fun k h => ?_)
  have hn : n ≤ k := by omega
  have hm : m ≤ k := by omega
  rw [glimpse,glimpse,dite_eq_left hn,dite_eq_left hm]
  have ha := mix_related (ht k (by omega) hn hm) (v k) (hv k)
  rwa [atFin_back (by simpa using hk),atFin_back (by simpa using hl)] at ha

#print axioms end_exists
#print axioms atEnd_same
#print axioms glimpse_same

end WeightProof.Bases
