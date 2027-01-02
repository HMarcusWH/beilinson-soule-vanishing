import PlaneSymmetry

/-!
The degree-three defect is invariant under duality on a commuting subgroup. Inversion forces vanishing by rational parity.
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

variable {D T : Subgroup G} {τ : G →* G} {c : V}


variable {φ : G →* G} {r : Form G}
structure StartData (B : Design G V) (a b : V) (τ : G →* G) (D T : Subgroup G) (u : G) : Prop where
  ordered : Ordered B
  first : Base B 1 [a]
  pair : Base B 2 [a,b]
  inv : τ.comp τ = MonoidHom.id _
  stable : StableUnder T τ
  retract : Retracts T (fixers B [a])
  le : D ≤ T
  carries : Carries (fixers B [a,b]) D 3
  comm : ∀ a b : D, a*b = b*a
  inverts : ∀ z ∈ D, τ z = z⁻¹
  fixed : τ u = u
  exchanges : move B u [a] = [b]
  normal : ∀ z ∈ D, u * z * u⁻¹ ∈ D

theorem spread_single (B : Design G V) (a : V) (f : Form G) :
    Signed (spread B [a] f) := by
  intro I x y L
  have he (v w : V) : ¬∃ g, move B g [a] = I ++ v :: w :: L := by
    rintro ⟨g,hg⟩
    have hh := congrArg List.length hg
    simp only [move_length,List.length_append,List.length_cons,List.length_nil] at hh
    omega
  rw [spread,dite_eq_right (he y x),spread,dite_eq_right (he x y),neg_zero]

theorem spread_first (hb : Base B 1 [a]) (hg : Global f) (hf : Fixed (fixers B [a]) r)
    (he : ∀ x ∈ Degree G (d+1), r (raw x) = f x) :
    Ladder B f 1 d (spread B [a] r) := by
  refine .next (.start _ hg) (spread_natural hf) (spread_single _ _ _) ?_
  intro K hk x hx
  obtain ⟨v,rfl⟩ := hb.2 K hk
  have hh := spread_at hf v (raw (shift v⁻¹ x))
  rw [show raw (shift v⁻¹ x) = shift v⁻¹ (raw x) from raw_send _ _,← shift_mul,
    inv_mul_cancel,shift_one] at hh
  have hv := he (shift v⁻¹ x) (send_degree _ hx)
  rw [hh,← show raw (shift v⁻¹ x) = shift v⁻¹ (raw x) from raw_send _ _,hv]
  exact (hg v⁻¹ x).trans (congrArg (fun t : Form G => t x)
    (initial_one f (B.act v a))).symm

theorem start_two (hs : StartData B a b τ D T u) (hg : Global f)
    (hf : ∀ x, f (push τ x) = f x) (hk : Kills (fixers B [a]) 4 f) :
    ∃ r h, Ladder B f 1 3 r ∧ Natural B h ∧ Signed h ∧
      Integrates B 2 3 (faces r) h := by
  obtain ⟨r,hr,he,hτ⟩ := adjust_relative hs.inv hf hs.retract hs.stable hk
  have ht := spread_first hs.first hg hr he
  have hn := natural_faces (ladder_natural ht)
  have hc := ladder_closed ht hs.pair.1
  have hi := natural_fixed hn [a,b]
  have hi' : Fixed D (faces (spread B [a] r) [a,b]) := by
    obtain ⟨hv,_⟩ := hs.carries
    exact fun z hz => hi _ (hv hz)
  have hD := inverse_kills hs.comm hs.inverts hi' hc
    (adjust_pair hs.exchanges hs.fixed hs.le hs.normal hr hτ)
  have hK := carries_kills hs.carries hi hc hD
  obtain ⟨t,ht',ht''⟩ := integrate_orbit hs.pair hn hK
  exact ⟨_,_,ht,mean_natural _ ht',signed_mean _ _,
    mean_integrates hs.ordered (signed_faces (ladder_signed ht)) ht''⟩

#print axioms spread_single
#print axioms spread_first
#print axioms start_two

end WeightProof.Frame
