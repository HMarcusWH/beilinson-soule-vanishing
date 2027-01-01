import PlaneBegin

/-!
Relative cycles, stabilizers and annihilation transport under relabelling and under the group action.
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
variable {φ : G →* G} {r : Form G} {J : List V}

theorem fixes_all (B : Design G V) (u : G) (L : List V) :
    u ∈ fixers B L ↔ ∀ v ∈ L, B.act u v = v := by
  change move B u L = L ↔ _
  induction L with
  | nil => simp [move]
  | cons a L ih =>
    rw [show move B u (a::L) = B.act u a :: move B u L from rfl,
      List.cons.injEq,ih,List.forall_mem_cons]

theorem fixers_perm (B : Design G V) (hj : J.Perm L) : fixers B J = fixers B L := by
  ext u
  simp only [fixes_all,hj.mem_iff]

theorem relative_move (hL : move B u L = J) (hr : raw x ∈ rel (fixers B J : Set G)) :
    raw (shift u⁻¹ x) ∈ rel (fixers B L : Set G) := by
  rw [shift,raw_send]
  refine send_rel _ ?_ hr
  intro t ht
  change move B t J = J at ht
  have hh : u*t*u⁻¹ ∈ fixers B L := by
    change move B _ L = L
    rw [move_mul,move_mul,hL,ht,← hL,← move_mul,mul_inv_cancel,move_one]
  refine ⟨_,hh,fun z => ?_⟩
  change shift u⁻¹ (shift t z) = shift (u*t*u⁻¹) (shift u⁻¹ z)
  rw [← shift_mul,← shift_mul,← mul_assoc,inv_mul_cancel_left]

theorem natural_move (hn : Natural B h) (hm : move B u L = J) (x : Chain G) :
    h J x = h L (shift u⁻¹ x) := by
  have ha := hn u L (shift u⁻¹ x)
  rwa [hm,← shift_mul,inv_mul_cancel,shift_one] at ha

theorem kills_move (hn : Natural B h) (hm : move B u L = J)
    (hk : Kills (fixers B L) q (h L)) : Kills (fixers B J) q (h J) := by
  intro x hx hr
  rw [natural_move hn hm]
  exact hk _ (send_degree _ hx) (relative_move hm hr)

omit [Group G] in
theorem signed_or {M : Type} [AddCommGroup M] {t : List V → M}
    (ht : Signed t) (I : List V) (hp : L.Perm J) :
    t (I ++ L) = t (I ++ J) ∨ t (I ++ L) = -t (I ++ J) := by
  induction hp generalizing I with
  | nil => exact .inl rfl
  | cons a _ ih => simpa only [List.append_assoc,List.singleton_append] using ih (I ++ [a])
  | swap a b K => exact .inr (ht I a b K)
  | trans _ _ ih ih' =>
    rcases ih I with he|he <;> rcases ih' I with he'|he' <;> simp [he,he']

theorem kills_perm (hs : Signed h) (hp : J.Perm L)
    (hk : Kills (fixers B L) q (h L)) : Kills (fixers B J) q (h J) := by
  rw [fixers_perm B hp]
  intro x hx hr
  have ht := signed_or hs [] hp
  rw [List.nil_append,List.nil_append] at ht
  rcases ht with e|e
  · rw [e,hk x hx hr]
  rw [e,LinearMap.neg_apply,hk x hx hr,neg_zero]

theorem closed_on_orbit (hb : Base B p L) (hf : Fixed (fixers B L) f)
    (hc : Closed d f) (hJ : Full B p J) : Closed d (spread B L f J) := by
  obtain ⟨a,rfl⟩ := hb.2 J hJ
  intro z hz
  have hw := spread_at hf a (raw (shift a⁻¹ z))
  rw [show raw (shift a⁻¹ z) = shift a⁻¹ (raw z) from raw_send _ _,← shift_mul,
    inv_mul_cancel,shift_one] at hw
  rw [hw,← show raw (shift a⁻¹ z) = shift a⁻¹ (raw z) from raw_send _ _]
  exact hc (shift a⁻¹ z) (send_degree _ hz)

#print axioms fixes_all
#print axioms fixers_perm
#print axioms relative_move
#print axioms natural_move
#print axioms kills_move
#print axioms signed_or
#print axioms kills_perm
#print axioms closed_on_orbit

end WeightProof.Frame
