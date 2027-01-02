import AnchorSplit
import AnchorExterior

/-!
Test the three primitive directions and both orders of the exterior
equation against an arbitrary quotient containing the boundaries.
Every individual test needs one component with nonzero image.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

open WeightProof.SubgroupLayers

variable {G H : Type} [Group G] [Group H] {d m : ℕ} {L J : G →* H}
  {p q : ℚ} {z : Chain G} {a : Chain (G × G)} {b : Chain H} {U : Subgroup H}

def Sees (W : Submodule ℚ (Chain G)) (ρ : H →* G) (U : Subgroup H) (d : ℕ) (x : Chain H) :=
  ∃ r ∈ roots U d x, Detected W ((loops U d x r).map ρ) d (x.support.card * flowCost (d+1))

theorem detected_infinite (hd : 0 < d) {W : Submodule ℚ (Chain H)} (hw : Boundary H d ≤ W)
    (h : Detected W U d m) : Infinite U := by
  obtain ⟨z,hz,hn,_⟩ := h
  by_contra ht
  have : Finite U := not_infinite_iff_finite.mp ht
  let _ := Fintype.ofFinite U
  obtain ⟨y,hy,ey,_⟩ := fill_finite hd hz
  exact hn (hw ⟨_,push_graded U.subtype hy,by rw [bd_push,ey]⟩)

theorem diagonal_detect (hd : 3 ≤ d) (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    {W : Submodule ℚ (Chain G)} (hw : Boundary G d ≤ W) (hn : z ∉ W) (i : Fin 3) :
    Sees W (proj G i) (side G i) d a := by
  obtain ⟨h0,h1⟩ := side_equations (by omega) hz ea i
  have ht := push_cycle (inc G i) (signed_cycle i hz).1
  apply detect hd (graded_le ha) ht h0 (congrArg N h1) hw
  rw [push_push,retract,push_id,signed]
  split
  · exact hn
  exact fun h => hn (W.neg_mem_iff.mp h)

theorem exterior_detect (hd : 3 ≤ d) (hq : q ≠ 0) (hz : z ∈ Cycle G d)
    (hb : b ∈ Graded H (d+1)) (eb : bd b = p • push L z - q • push J z)
    (hs : Separates U L J z) {W : Submodule ℚ (Chain H)}
    (hw : Boundary H d ≤ W) (hn : push J z ∉ W) :
    Sees W (MonoidHom.id H) U d b := by
  have ht := (Cycle H d).neg_mem ((Cycle H d).smul_mem q (push_cycle J hz))
  obtain ⟨h0,h1⟩ := exterior_equations (by omega) hz eb hs
  apply detect hd (graded_le hb) ht h0 (congrArg N h1) hw
  rw [push_id]
  exact fun h => hn ((W.smul_mem_iff hq).mp (W.neg_mem_iff.mp h))

theorem diagonal_from_gauge (hd : 3 ≤ d) (hz : z ∈ Cycle G d)
    (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    {i : Fin 3} {c : G × G → G} {K : Subgroup G} (hc : Gauge (side G i) c)
    (h : Covers K (proj G i) c (side G i) d a) :
    ComesFrom K d (signed i z) (a.support.card * flowCost (d+1)) := by
  obtain ⟨h0,h1⟩ := side_equations (by omega) hz ea i
  have ht := push_cycle (inc G i) (signed_cycle i hz).1
  have hh := gauge_descent hd (graded_le ha) ht h0 (congrArg N h1) hc h
  rwa [push_push,retract,push_id] at hh

#print axioms detected_infinite
#print axioms diagonal_detect
#print axioms exterior_detect
#print axioms diagonal_from_gauge

end WeightProof.Anchor
