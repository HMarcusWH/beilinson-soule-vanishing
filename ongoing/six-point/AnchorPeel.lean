import AnchorPanels
import AnchorDiagonal

/-!
A quantitative filling criterion. The core is computed only from the
positions in the input, without coefficient solving. Any sequence of
free-face deletions that exhausts the family suffices.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

variable {H : Type} [Group H] {d : ℕ} {U : Subgroup H} {s t : Slat H}

theorem fixed_lift (U : Subgroup H) {x : Chain H} (hx : x ∈ Degree H (d+1)) :
    alternate d (liftFace U (d+1) x) = liftFace U (d+1) x := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hl : s.len = d+1 := (Finsupp.mem_supported _ _).mp hx hs
  have hm : one s ∈ Degree H (d+1) := Finsupp.single_mem_supported _ _ hl
  have he : edge U (one s) ∈ Degree H d := (Degree H d).sub_mem
    (select_degree U (raw_degree hm)).1 (raw_degree (select_degree U hm).1)
  rw [lift_one,shift,alternate_send _ (fun _ _ h => mul_right_cancel h),
    flow,LinearMap.comp_apply,Nat.add_sub_cancel,idempotent he]

theorem obstruction (hd : 3 ≤ d) {x : Chain H} (hx : x ∈ Degree H (d+1))
    (hb : liftFace U d (bd x) = 0)
    (hn : raw (liftFace U (d+1) x) ≠ 0) : HasCore d (panels U d x) := by
  have hy : liftFace U (d+1) x ∈ Degree H d := (lift_bound U hx).1
  have h := cover_lift hd hx hb
  have hc : ∀ S ∈ panels U d x, S.card ≤ d-1+1 := fun S hs =>
    (panel_size hx hs).trans (by omega)
  have he := alternate_raw d (liftFace U (d+1) x)
  rw [fixed_lift U hx] at he
  have h' := core_of_cycle (d := d-1) (by omega) (raw_degree hy) (raw_raw _) h hc
    (he ▸ hn : alternate (d-1) (raw (liftFace U (d+1) x)) ≠ 0)
  rwa [show d-1+1 = d by omega] at h'

def peelCost (d m n : ℕ) := m * flowCost (d+1) + recoveryCost d m n

theorem peel (hd : 3 ≤ d) {x t : Chain H} (hx : x ∈ Degree H (d+1))
    (ht : t ∈ Cycle H d) (hp : ¬ HasCore d (panels U d x)) (hb : liftFace U d (bd x) = 0)
    (he : N (alternate d (select U (bd x))) = N (alternate d t)) :
    ∃ b ∈ Graded H (d+1), bd b = t ∧
      b.support.card ≤ peelCost d x.support.card t.support.card := by
  have hr : raw (liftFace U (d+1) x) = 0 := by
    by_contra hn
    exact hp (obstruction hd hx hb hn)
  obtain ⟨hy,cy⟩ := lift_bound U hx
  obtain ⟨v,hv,ev,cv⟩ := fill_of_lift (d := d) (by omega) hy hr (N_lift _ _ _)
  obtain ⟨b,hb',eb,cb⟩ := recover hx ht hv ev he
  exact ⟨b,hb',eb,cb.trans (Nat.add_le_add_right (cv.trans cy) _)⟩

theorem no_core (hd : 3 ≤ d) {x : Chain H} (hx : x ∈ Degree H (d+1))
    (hf : 2 * (x.support.filter (Layer U d)).card ≤ d) :
    ¬ HasCore d (panels U d x) := by
  intro h
  have := (core_size h).trans ((panel_count U hd hx).trans hf)
  omega


variable {G : Type} [Group G] {i j : Fin 3} {z : Chain G} {a : Chain (G × G)}

theorem peel_diagonal (hd : 3 ≤ d) (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (h : ¬ HasCore d (panels (side G i) d a)) :
    ∃ b ∈ Graded G (d+1), bd b = z ∧
      b.support.card ≤ peelCost d a.support.card z.support.card := by
  obtain ⟨h0,h1⟩ := side_equations (by omega) hz ea i
  obtain ⟨ht,et⟩ := signed_cycle i hz
  obtain ⟨v,hv,ev,cv⟩ := peel hd (graded_le ha) (push_cycle (inc G i) ht) h h0 (congrArg N h1)
  obtain ⟨b,hb,eb,cb⟩ := retract_fill i hv ev
  have sc := (map_bound (Slat.map (inc G i)) (signed i z)).trans (congrArg Finset.card et).le
  exact ⟨b,hb,eb,cb.trans (cv.trans
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ sc) _) _))⟩

theorem few_layers (hd : 3 ≤ d) (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (h : 2 * (a.support.filter (Layer (side G i) d)).card ≤ d) :
    ∃ b ∈ Graded G (d+1), bd b = z ∧
      b.support.card ≤ peelCost d a.support.card z.support.card :=
  peel_diagonal hd hz ha ea (no_core hd (graded_le ha) h)

#print axioms fixed_lift
#print axioms obstruction
#print axioms peel
#print axioms no_core
#print axioms peel_diagonal
#print axioms few_layers

end WeightProof.Anchor
