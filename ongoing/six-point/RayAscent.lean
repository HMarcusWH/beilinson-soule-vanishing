import RayPair
import RayOrbit
import PaintDual

/-!
Ascent to configuration cocycles in every degree at least two for doubly transitive marks with a retract and finite stabilizers of triples.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open WeightProof.Shear

variable {B : Design G V} {h g : Row G V} {L : List V} {f : Form G}
  {K U : Subgroup G} {x : Chain G} {a b : V} {u : G}

structure PairData (B : Design G V) (a b : V) : Prop where
  ordered : Ordered B
  first : Base B 1 [a]
  pair : Base B 2 [a,b]
  retract : Retracts (fixers B [a,b]) (fixers B [a])
  finite : ShortFixers B

theorem pair_rise (hs : PairData B a b) (hf : Global f) (hk : Kills (fixers B [a]) (q+2) f) :
    ∃ h, Ladder B f 2 q h := by
  have h0 : Ladder B f 0 (q+2) (initial f) := .start _ hf
  have hn := natural_faces (ladder_natural h0)
  obtain ⟨h,hh,he⟩ := integrate_orbit hs.first hn (q := q+2)
    (by rwa [initial_one])
  obtain ⟨t,hu⟩ := hs.pair.2 [b,a] (flip_full B hs.pair.1)
  have hc : Closed (q+1) (faces h [a,b]) :=
    closed_faces (fun K _ => faces_sq (initial f) K) he hs.pair.1
  obtain ⟨c,hc,hc',hv⟩ := pair_corrector hs.first hu hs.retract hh hc
  have hi : Integrates B 1 (q+2) (faces (initial f)) (corrected h c) := by
    intro K hK y hy
    rw [corrected,ite_eq_left hK.2,LinearMap.add_apply,he _ hK _ hy,LinearMap.smul_apply,
      hc' K hK y hy,smul_zero,add_zero]
  have hl : Ladder B f 1 (q+1) (corrected h c) :=
    .next h0 (corrected_natural hh hc) (corrected_signed _ _) hi
  have ht : Kills (fixers B [a,b]) (q+1) (faces (corrected h c) [a,b]) := by
    intro x hx hr
    obtain ⟨ha,hb⟩ := hv _ hx hr
    rw [pair_face,corrected_at,corrected_at,LinearMap.sub_apply,LinearMap.add_apply,
      LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,ha,hb,pair_face,
      LinearMap.sub_apply,smul_eq_mul,smul_eq_mul]
    ring
  obtain ⟨g,hg,hg'⟩ := integrate_orbit hs.pair (natural_faces (ladder_natural hl)) ht
  exact ⟨_,.next hl (mean_natural _ hg) (signed_mean _ _)
    (mean_integrates hs.ordered (signed_faces (ladder_signed hl)) hg')⟩

theorem pair_ladder (hd : 2 ≤ d) (hs : PairData B a b) (hf : Global f)
    (hk : Kills (fixers B [a]) d f) :
    ∃ g, Ladder B f d 0 g := by
  obtain ⟨q,rfl⟩ : ∃ q, d = q+2 := ⟨d-2,by omega⟩
  obtain ⟨g,hg⟩ := pair_rise hs hf hk
  exact rise_short hs.finite hs.ordered (p := 1) (by omega) (by omega) hg

theorem pair_functional (hd : 2 ≤ d) (hs : PairData B a b) (ℓ : Hom G d →ₗ[ℚ] ℚ)
    (hi : ∀ y, ℓ (fwd d (fixers B [a]).subtype y) = 0) :
    ∃ t, Config B d t ∧ Accounts B d t ℓ := by
  obtain ⟨f,hf,hk,hl⟩ := lift_functional _ ℓ hi
  obtain ⟨g,hg⟩ := pair_ladder hd hs hf hk
  have hp : 0 < d := by omega
  exact ⟨_,sample_config hp hg,fun x S hw A b hp' ha =>
    (read_top hp hg x.property hw hp' ha).trans (hl x)⟩

theorem pair_exact (hd : 2 ≤ d) (hr : room B (d+1)) (hs : PairData B a b)
    {z : Cycle G d} {S : Finset G} {A : List V} {v : V}
    (hw : Within S z.val) (hp : A.length = d) (ha : Ready B S (A ++ [v])) :
    ClearAt B d v A z.val ↔
      cl d z ∈ LinearMap.range (fwd d (fixers B [a]).subtype) := by
  refine ⟨fun ht => ?_,clear_of (by omega) hr hs.first.1 z.property hw hp ha⟩
  by_contra hn
  obtain ⟨ℓ,hh,he⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨t,hc,hg⟩ := pair_functional hd hs ℓ (fun y => he ⟨y,rfl⟩)
  exact hh ((hg z S hw A v hp ha).symm.trans (ht t hc))

#print axioms pair_rise
#print axioms pair_ladder
#print axioms pair_functional
#print axioms pair_exact

end WeightProof.Frame
