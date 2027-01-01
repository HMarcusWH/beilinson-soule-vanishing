import RayTransport

/-!
Integrate on every orbit with finite stabilizer. The choice of orbit representative is invariant under transport.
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

def ancestry (B : Design G V) (L : List V) := {I | ∃ u, move B u I = L}

theorem ancestry_move (B : Design G V) (L : List V) (u : G) :
    ancestry B (move B u L) = ancestry B L := by
  ext I
  change (∃ a, move B a I = move B u L) ↔ ∃ a, move B a I = L
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a*u⁻¹,by rw [move_mul,ha,← move_mul,mul_inv_cancel,move_one]⟩
  rintro ⟨a,ha⟩
  exact ⟨a*u,by rw [move_mul,ha]⟩

theorem single_natural (hn : Natural B h) (hk : Kills (fixers B L) q (h L)) :
    ∃ g, Natural B g ∧ ∀ a, ∀ x ∈ Degree G q, g (move B a L) (raw x) = h (move B a L) x := by
  obtain ⟨f,hf,he⟩ := primitive_of_kills hk
  refine ⟨spread B L f,spread_natural hf,?_⟩
  intro a x hx
  have ha := hn a L (shift a⁻¹ x)
  rw [← shift_mul,inv_mul_cancel,shift_one] at ha
  have ht := spread_at hf a (raw (shift a⁻¹ x))
  rw [show raw (shift a⁻¹ x) = shift a⁻¹ (raw x) from raw_send _ _,← shift_mul,
    inv_mul_cancel,shift_one] at ht
  rw [ha,ht,← show raw (shift a⁻¹ x) = shift a⁻¹ (raw x) from raw_send _ _]
  exact he _ (send_degree _ hx)

theorem integrate_many (hn : Natural B h) (hk : ∀ L, Full B p L → Kills (fixers B L) q (h L)) :
    ∃ g, Natural B g ∧ Integrates B p q h g := by
  have hh (S : Set (List V)) : ∃ g, Natural B g ∧ ∀ L, Full B p L → ancestry B L = S →
      ∀ x ∈ Degree G q, g L (raw x) = h L x := by
    by_cases he : ∃ I, Full B p I ∧ ancestry B I = S
    · obtain ⟨I,hi,rfl⟩ := he
      obtain ⟨g,hg,hg'⟩ := single_natural hn (hk I hi)
      refine ⟨g,hg,fun L _ hL => ?_⟩
      have hm : I ∈ ancestry B L := by rw [hL];exact ⟨1,move_one B I⟩
      obtain ⟨u,rfl⟩ := hm
      exact hg' u
    exact ⟨h,hn,fun L hL hL' => False.elim (he ⟨L,hL,hL'⟩)⟩
  choose g hg he using hh
  refine ⟨fun L => g (ancestry B L) L,?_,fun L hL => he _ L hL rfl⟩
  intro u K z
  simp only [ancestry_move]
  exact hg _ u K z

def ShortFixers (B : Design G V) :=
  ∀ p, 3 ≤ p → ∀ L, Full B p L → Finite (fixers B L)

theorem rise_short (hs : ShortFixers B) (ho : Ordered B) (hd : p+1+q=d)
    (hp : 2 ≤ p+1) (ht : Ladder B f (p+1) q h) : ∃ g, Ladder B f d 0 g := by
  induction q generalizing p h with
  | zero => rw [← hd];exact ⟨h,ht⟩
  | succ q ih =>
    have hn := natural_faces (ladder_natural ht)
    have hk : ∀ K, Full B (p+1+1) K → Kills (fixers B K) (q+1) (faces h K) := by
      intro K hK
      have := hs _ (by omega) _ hK
      exact relative_finite (by omega) (natural_fixed hn _) (ladder_closed ht hK)
    obtain ⟨u,hu,hu'⟩ := integrate_many hn hk
    exact ih (by omega) (by omega) (.next ht (mean_natural _ hu) (signed_mean _ _)
      (mean_integrates ho (signed_faces (ladder_signed ht)) hu'))

#print axioms ancestry_move
#print axioms single_natural
#print axioms integrate_many
#print axioms rise_short

end WeightProof.Frame
