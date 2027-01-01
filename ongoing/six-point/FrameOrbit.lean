import FrameRows

/-!
Extend a primitive at one frame to the entire orbit. The pointwise
stabilizer makes this construction independent of transport choices.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {B : Design G V} {h g : Row G V} {L : List V}

def spread (B : Design G V) (L : List V) (f : Form G) : Row G V := fun K =>
  if he : ∃ a : G, move B a L = K then f.comp (shift he.choose⁻¹) else 0

theorem spread_at {f : Form G} (hf : Fixed (fixers B L) f) (a : G) (x : Chain G) :
    spread B L f (move B a L) (shift a x) = f x := by
  have he : ∃ b, move B b L = move B a L := ⟨a,rfl⟩
  rw [spread,dite_eq_left he,LinearMap.comp_apply,← shift_mul]
  apply hf
  change move B _ L = L
  have hb := he.choose_spec
  generalize he.choose = b at hb ⊢
  rw [move_mul,← hb,← move_mul,mul_inv_cancel,move_one]

theorem spread_natural {f : Form G} (hf : Fixed (fixers B L) f) :
    Natural B (spread B L f) := by
  intro a K x
  by_cases he : ∃ b : G, move B b L = K
  · obtain ⟨b,rfl⟩ := he
    have hh := spread_at hf (b*a) (shift b⁻¹ x)
    have hg := spread_at hf b (shift b⁻¹ x)
    rw [move_mul,shift_mul,← shift_mul b⁻¹ b,inv_mul_cancel,shift_one] at hh
    rw [← shift_mul,inv_mul_cancel,shift_one] at hg
    exact hh.trans hg.symm
  have he' : ¬ ∃ b : G, move B b L = move B a K := by
    rintro ⟨b,hb⟩
    exact he ⟨b*a⁻¹,by rw [move_mul,hb,← move_mul,mul_inv_cancel,move_one]⟩
  rw [spread,dite_eq_right he',spread,dite_eq_right he]
  rfl

theorem integrate_orbit (hb : Base B p L) (hn : Natural B h)
    (hk : Kills (fixers B L) q (h L)) :
    ∃ g, Natural B g ∧ Integrates B p q h g := by
  obtain ⟨f,hf,he⟩ := primitive_of_kills hk
  refine ⟨spread B L f,spread_natural hf,?_⟩
  intro K hK x hx
  obtain ⟨a,rfl⟩ := hb.2 K hK
  have ha := hn a L (shift a⁻¹ x)
  rw [← shift_mul,inv_mul_cancel,shift_one] at ha
  have ht := spread_at hf a (raw (shift a⁻¹ x))
  rw [show raw (shift a⁻¹ x) = shift a⁻¹ (raw x) from raw_send _ _,← shift_mul,
    inv_mul_cancel,shift_one] at ht
  rw [ha,ht,← show raw (shift a⁻¹ x) = shift a⁻¹ (raw x) from raw_send _ _]
  exact he _ (send_degree _ hx)

theorem integrate_swap (hb : Base B p L) (hp : 2 ≤ p) (ht : Swap B q L)
    (hn : Natural B h) (hs : Skew B p h) (hc : Closed q (h L)) :
    ∃ g, Natural B g ∧ Skew B p g ∧ Integrates B p q h g := by
  obtain ⟨g,hg,he⟩ := integrate_orbit hb hn (kills_of_swap hn hs hp hb.1 hc ht)
  exact ⟨skewPart g,natural_part hg,skew_part _ _ _,integrate_part hp hs he⟩

#print axioms spread_at
#print axioms spread_natural
#print axioms integrate_orbit
#print axioms integrate_swap

end WeightProof.Frame
