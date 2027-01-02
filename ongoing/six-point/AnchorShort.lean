import AnchorOrbit
import AnchorGap
import AnchorPeel

/-!
A quantitative two-stage contraction. A short raw differential comes
from one vertex set. Cone it there, use the translation lemma on the
result, and contract what remains before taking coinvariants.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

variable {H : Type} [Group H] {S : Finset H} {d : ℕ} {x : Chain H}

def shortCost (d m : ℕ) := m + (m * (d+1) * altCost d) * (d+3)

theorem short_fill (hd : 2 ≤ d) (hx : x ∈ Degree H d) (he : alternate d x = x)
    (hn : N (raw x) = 0) {C : Finset (Finset H)} (h : Cover C (raw x))
    (hc : ∀ S ∈ C, S.card ≤ d) (hs : C.card < 2*d) :
    ∃ b ∈ Graded H (d+1), bd b = N x ∧ b.support.card ≤ shortCost d x.support.card := by
  by_cases h0 : raw x = 0
  · obtain ⟨b,hb,eb,cb⟩ := fill_of_lift (by omega) hx h0 rfl
    exact ⟨b,hb,eb,cb.trans (Nat.le_add_right ..)⟩
  have er : alternate (d-1) (raw x) = raw x := by rw [← alternate_raw,he]
  have hc' : ∀ S ∈ C, S.card ≤ d-1+1 := fun S hh => (hc S hh).trans (by omega)
  obtain ⟨B,hb,hh⟩ := short_cycle (d := d-1) (by omega) (raw_degree hx) er (raw_raw _) h hc'
    (by omega) h0
  have hb' : B.card = d+1 := by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  let t := cone v (raw x)
  have ht : t ∈ Degree H d := by
    simpa only [show d-1+1 = d by omega] using cone_degree v (raw_degree hx)
  have ct : t.support.card ≤ x.support.card*(d+1) :=
    (map_bound (add v) _).trans (raw_bound hx)
  have wt : Within B t := by
    intro s h'
    obtain ⟨u,hu,hu'⟩ := from_map (cone v) h'
    rw [cone_one] at hu'
    rw [from_one hu',entries]
    exact Finset.insert_subset hv (hh u hu)
  let y := alternate d t
  obtain ⟨hy,cy⟩ := alternate_degree ht
  have sy : y.support.card ≤ x.support.card*(d+1)*altCost d :=
    cy.trans (Nat.mul_le_mul_right _ ct)
  have ey : raw y = raw x := by
    rw [show y = alternate d t from rfl,alternate_raw,show t = cone v (raw x) from rfl,
      raw_fills (d := d-1) (by omega) (raw_degree hx) (raw_raw _),er]
  obtain ⟨b,hb,eb,cb⟩ := orbit_fill hd hy (idempotent ht) (by rwa [ey]) hb' (alternate_within ht wt)
  have hxy := (Degree H d).sub_mem hx hy
  have h0' : raw (x-y) = 0 := by rw [map_sub,ey,sub_self]
  obtain ⟨u,hu,eu,cu⟩ := fill_of_lift (by omega) hxy h0' rfl
  refine ⟨u+b,(Graded H _).add_mem hu hb,?_,?_⟩
  · rw [map_add,eu,eb,map_sub,sub_add_cancel]
  unfold shortCost
  refine (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le ..).trans
    ((Nat.add_le_add (cu.trans (sub_bound x y)) cb).trans ?_))
  rw [Nat.add_assoc, Nat.add_comm y.support.card, ← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ sy) _

def doubleCost (d m n : ℕ) := shortCost d (m*flowCost (d+1)) + recoveryCost d m n

theorem short_mono {m n : ℕ} (h : m ≤ n) : shortCost d m ≤ shortCost d n :=
  Nat.add_le_add h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)))

theorem double_fill (hd : 3 ≤ d) {U : Subgroup H} {t : Chain H}
    (hx : x ∈ Degree H (d+1)) (ht : t ∈ Cycle H d)
    (hp : (panels U d x).card < 2*d) (hb : liftFace U d (bd x) = 0)
    (he : N (alternate d (select U (bd x))) = N (alternate d t)) :
    ∃ b ∈ Graded H (d+1), bd b = t ∧
      b.support.card ≤ doubleCost d x.support.card t.support.card := by
  obtain ⟨hy,cy⟩ := lift_bound U hx
  have hn : N (raw (liftFace U (d+1) x)) = 0 := by
    rw [← bd_eq,← bd_N,N_lift,flow_eq,he,map_sub,bd_bd,sub_zero]
    obtain ⟨p,_,ep,_⟩ := alternate_homotopy ht
    rw [ep,map_sub,bd_bd,sub_zero]
    exact ht.2
  obtain ⟨v,hv,ev,cv⟩ := short_fill (by omega) hy (fixed_lift _ hx) hn
    (cover_lift hd hx hb) (fun _ hs => panel_size hx hs) hp
  rw [N_lift] at ev
  obtain ⟨b,hb',eb,cb⟩ := recover hx ht hv ev he
  exact ⟨b,hb',eb,cb.trans (Nat.add_le_add_right (cv.trans (short_mono cy)) _)⟩

#print axioms short_fill
#print axioms short_mono
#print axioms double_fill

end WeightProof.Anchor
