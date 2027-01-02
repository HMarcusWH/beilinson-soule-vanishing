import AnchorTarget

/-!
Use each of the three retractions separately. The other two images are
thin even when the cycle has degeneracies or an arbitrarily large support.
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

variable {G : Type} [Group G] {i j : Fin 3} {z : Chain G} {a : Chain (G × G)}

def side (G : Type) [Group G] (i : Fin 3) : Subgroup (G × G) := (inc G i).range

theorem same_iff (i : Fin 3) (x y : G × G) :
    x * y⁻¹ ∈ side G i ↔ same i x y := by
  constructor
  · rintro ⟨g,he⟩
    have e₁ := congrArg Prod.fst he
    have e₂ := congrArg Prod.snd he
    fin_cases i
    · exact e₁.symm.trans e₂
    · exact mul_inv_eq_one.mp e₂.symm
    · exact mul_inv_eq_one.mp e₁.symm
  intro hi
  fin_cases i
  · exact ⟨x.1*y.1⁻¹,Prod.ext rfl hi⟩
  · exact ⟨x.1*y.1⁻¹,Prod.ext rfl (mul_inv_eq_one.mpr hi).symm⟩
  · exact ⟨x.2*y.2⁻¹,Prod.ext (mul_inv_eq_one.mpr hi).symm rfl⟩

theorem large_iff (i : Fin 3) (k : ℕ) (s : Slat (G × G)) :
    Large (side G i) k s ↔ large i k s := by
  simp only [Large,large,Block,same_iff]

theorem thin_inc (hne : i ≠ j) (s : Slat G) : Thin (side G i) (s.map (inc G j)) :=
  fun _ hx _ hy h => meet hne ((same_iff _ _ _).mp h) (on_inc j s hx hy)

def signed (i : Fin 3) (z : Chain G) := if i = 0 then z else -z

theorem signed_cycle (i : Fin 3) (hz : z ∈ Cycle G d) :
    signed i z ∈ Cycle G d ∧ (signed i z).support = z.support := by
  unfold signed
  split
  · exact ⟨hz,rfl⟩
  exact ⟨(Cycle G _).neg_mem hz,Finsupp.support_neg _⟩

theorem side_equations (hd : 2 ≤ d) (hz : z ∈ Cycle G d)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (i : Fin 3) :
    liftFace (side G i) d (bd a) = 0 ∧
    alternate d (select (side G i) (bd a)) = alternate d (push (inc G i) (signed i z)) := by
  change bd a = push (inc G 0) z - push (inc G 1) z - push (inc G 2) z at ea
  have keep (j : Fin 3) := keep_push d z (f := inc G j) (U := side G j) le_rfl
  have skip (j k : Fin 3) (h : j ≠ k) := ignore_push hd (graded_le hz.1) (fun s _ => thin_inc h s)
  rw [ea]
  fin_cases i
  · obtain ⟨h0,g0⟩ := keep 0
    obtain ⟨h1,g1⟩ := skip 0 1 (by decide)
    obtain ⟨h2,g2⟩ := skip 0 2 (by decide)
    simp [map_sub,h0,h1,h2,g0,g1,g2,signed]
  · obtain ⟨h0,g0⟩ := skip 1 0 (by decide)
    obtain ⟨h1,g1⟩ := keep 1
    obtain ⟨h2,g2⟩ := skip 1 2 (by decide)
    simp [map_sub,h0,h1,h2,g0,g1,g2,signed]
  · obtain ⟨h0,g0⟩ := skip 2 0 (by decide)
    obtain ⟨h1,g1⟩ := skip 2 1 (by decide)
    obtain ⟨h2,g2⟩ := keep 2
    simp [map_sub,h0,h1,h2,g0,g1,g2,signed]

theorem retract_fill (i : Fin 3) {v : Chain (G × G)} (hv : v ∈ Graded (G × G) (d+1))
    (ev : bd v = push (inc G i) (signed i z)) :
    ∃ b ∈ Graded G (d+1), bd b = z ∧ b.support.card ≤ v.support.card := by
  let w := push (proj G i) v
  have hw : w ∈ Graded G (d+1) := push_graded _ hv
  have ew : bd w = signed i z := by
    unfold w
    rw [bd_push,ev,push_push,retract,push_id]
  have cw : w.support.card ≤ v.support.card := map_bound (Slat.map (proj G i)) _
  unfold signed at ew
  split at ew
  · exact ⟨w,hw,ew,cw⟩
  exact ⟨-w,(Graded G _).neg_mem hw,by rw [map_neg,ew,neg_neg],by rwa [Finsupp.support_neg]⟩

theorem diagonal (hd : 3 ≤ d) (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (h : AlignedOn (side G i) d a) :
    ∃ b ∈ Graded G (d+1), bd b = z ∧
      b.support.card ≤ cost d a.support.card z.support.card := by
  obtain ⟨h0,h1⟩ := side_equations (by omega) hz ea i
  obtain ⟨ht,et⟩ := signed_cycle i hz
  obtain ⟨v,hv,ev,cv⟩ := fill hd (graded_le ha) (push_cycle (inc G i) ht) h h0 (congrArg N h1)
  obtain ⟨b,hb,eb,cb⟩ := retract_fill i hv ev
  have sc := (map_bound (Slat.map (inc G i)) (signed i z)).trans (congrArg Finset.card et).le
  exact ⟨b,hb,eb,cb.trans (cv.trans
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ sc) _) _))⟩

theorem few (hd : 3 ≤ d) (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (h : (a.support.filter (Layer (side G i) d)).card ≤ 1) :
    ∃ b ∈ Graded G (d+1), bd b = z ∧
      b.support.card ≤ cost d a.support.card z.support.card :=
  diagonal hd hz ha ea (aligned_of_few hd (graded_le ha) h)

#print axioms same_iff
#print axioms large_iff
#print axioms thin_inc
#print axioms signed_cycle
#print axioms side_equations
#print axioms retract_fill
#print axioms diagonal
#print axioms few

end WeightProof.Anchor
