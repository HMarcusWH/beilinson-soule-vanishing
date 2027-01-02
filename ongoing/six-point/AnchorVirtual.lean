import AnchorNull
import AnchorTransfer
import AnchorDetection

/-!
Test every finite-index subgroup of a component image. This yields
a sufficient condition for arbitrary support, also for infinite groups.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

open WeightProof.Modular

variable {G H : Type} [Group G] [Group H] {d : ℕ} {φ : G →* H}

open WeightProof.SubgroupLayers

variable {W : Submodule ℚ (Chain H)} {K : Subgroup H} {m : ℕ}

def VirtuallyFree (H : Type) [Group H] := ∃ L : Subgroup H, L.FiniteIndex ∧ IsFreeGroup L

theorem virtual_vanishing (hd : 2 ≤ d) (hf : VirtuallyFree H) {x : Chain H}
    (hx : x ∈ Cycle H d) : x ∈ Boundary H d := by
  obtain ⟨L,hL,hf⟩ := hf
  obtain ⟨t,ht,he,_⟩ := transfer_origin L hx
  have hh := (Boundary H d).add_mem he (push_boundary L.subtype (free_vanishing hd ht))
  rwa [sub_add_cancel] at hh

theorem detect_cover (hw : Boundary H d ≤ W) (h : Detected W K d m)
    (L : Subgroup K) [L.FiniteIndex] :
    ∃ t ∈ Cycle L d, push (K.subtype.comp L.subtype) t ∉ W ∧
      t.support.card ≤ Nat.card (K ⧸ L) * m := by
  obtain ⟨z,hz,hn,hs⟩ := h
  obtain ⟨t,ht,he,hs'⟩ := transfer_origin L hz
  refine ⟨t,ht,?_,hs'.trans (Nat.mul_le_mul_left _ hs)⟩
  intro hm
  have hh := hw (push_boundary K.subtype he)
  rw [map_sub,push_push] at hh
  have := W.add_mem hh hm
  rw [sub_add_cancel] at this
  exact hn this

theorem detect_not_virtual (hd : 2 ≤ d) (hw : Boundary H d ≤ W) (h : Detected W K d m) :
    ¬ VirtuallyFree K := by
  obtain ⟨z,hz,hn,_⟩ := h
  exact fun hf => hn (hw (push_boundary _ (virtual_vanishing hd hf hz)))

theorem no_short_correction (hw : Boundary H d ≤ W) (h : Detected W K d m)
    (L : Subgroup K) [L.FiniteIndex] {k : ℕ} (hk : 0 < k) (hd : k < d)
    (p : Chain L →ₗ[ℚ] Chain H) :
    ¬ Straight (K.subtype.comp L.subtype) k
      (push (K.subtype.comp L.subtype) - p.comp raw) := by
  obtain ⟨t,ht,hn,_⟩ := detect_cover hw h L
  exact fun he => hn (hw (kills_above hk hd he ht))

def VirtualTest (ρ : G →* H) (U : Subgroup G) (d : ℕ) (x : Chain G) : Prop :=
  ∀ r ∈ roots U d x, VirtuallyFree ((loops U d x r).map ρ)

theorem excludes_virtual (hd : 2 ≤ d) (hw : Boundary H d ≤ W) {U : Subgroup G} {x : Chain G}
    (h : Sees W φ U d x) : ¬ VirtualTest φ U d x := by
  obtain ⟨r,hr,h⟩ := h
  exact fun ht => detect_not_virtual hd hw h (ht r hr)

theorem diagonal_virtual (hd : 3 ≤ d) {z : Chain G} {a : Chain (G × G)} {i : Fin 3}
    (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (h : VirtualTest (proj G i) (side G i) d a) : z ∈ Boundary G d := by
  by_contra hn
  exact excludes_virtual (by omega) le_rfl (diagonal_detect hd hz ha ea le_rfl hn i) h

theorem exterior_virtual (hd : 3 ≤ d) {z : Chain G} {b : Chain H} {L J : G →* H} {p q : ℚ}
    {U : Subgroup H} (hq : q ≠ 0) (hz : z ∈ Cycle G d) (hb : b ∈ Graded H (d+1))
    (eb : bd b = p • push L z - q • push J z) (hs : Separates U L J z)
    (h : VirtualTest (MonoidHom.id H) U d b) : push J z ∈ Boundary H d := by
  by_contra hn
  exact excludes_virtual (by omega) le_rfl (exterior_detect hd hq hz hb eb hs le_rfl hn) h

#print axioms virtual_vanishing
#print axioms detect_cover
#print axioms detect_not_virtual
#print axioms no_short_correction
#print axioms excludes_virtual
#print axioms diagonal_virtual
#print axioms exterior_virtual

end WeightProof.Anchor
