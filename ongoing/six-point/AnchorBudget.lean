import AnchorCount
import AnchorShort
import Seven

/-!
Field-independent filling size for the diagonal equation. The support of
the original cycle enters only the cost, never the numerical criterion.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

open SixPoint.PureCut SixPoint.MixedFaces SixPoint.FullFaces

variable {G : Type} [Group G] {i j : Fin 3} {z : Chain G} {a : Chain (G × G)}
variable {d k q : ℕ} {s : Slat (G × G)}

theorem double_diagonal (hd : 3 ≤ d) (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (h : (panels (side G i) d a).card < 2*d) :
    ∃ b ∈ Graded G (d+1), bd b = z ∧
      b.support.card ≤ doubleCost d a.support.card z.support.card := by
  obtain ⟨h0,h1⟩ := side_equations (by omega) hz ea i
  obtain ⟨ht,et⟩ := signed_cycle i hz
  obtain ⟨v,hv,ev,cv⟩ := double_fill hd (graded_le ha) (push_cycle (inc G i) ht) h h0 (congrArg N h1)
  obtain ⟨b,hb,eb,cb⟩ := retract_fill i hv ev
  have sc := (map_bound (Slat.map (inc G i)) (signed i z)).trans (congrArg Finset.card et).le
  exact ⟨b,hb,eb,cb.trans (cv.trans
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ sc) _) _))⟩

def targetCount (d : ℕ) := if Even d then max 4 (d/2+1) else 1

def minimum (d : ℕ) := threshold d (targetCount d)

def sourceCost (d m n : ℕ) := ThreeCycle.bound d + m + (n + m*(d+2))*price d

def budget (d m n : ℕ) := max (doubleCost d m n) (sourceCost d m n)

theorem budget_mono {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    budget d m n ≤ budget d m' n' := by
  unfold budget doubleCost recoveryCost sourceCost
  exact max_le_max (Nat.add_le_add (short_mono (Nat.mul_le_mul_right _ hm))
    (Nat.add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_right _ hn)))
    (Nat.add_le_add (Nat.add_le_add_left hm _)
      (Nat.mul_le_mul_right _ (Nat.add_le_add hn (Nat.mul_le_mul_right _ hm))))

theorem few_sources (hd : 4 ≤ d) (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (i : Fin 3) (hi : (sources a i).card < targetCount d) :
    ∃ b ∈ Graded G (d+1), bd b = z ∧ b.support.card ≤ sourceCost d a.support.card z.support.card := by
  have hw : HighSources.Width G d 1 := by
    intro x _ t ht he
    exact Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,he.le⟩⟩
  unfold targetCount at hi
  split at hi
  · rename_i he
    by_cases h : (sources a i).card ≤ 3
    · exact Fifteen.sparse hd he hz ha ea i h
    obtain ⟨q,hq⟩ := he
    rw [← two_mul] at hq
    subst d
    obtain ⟨b,hb,eb,cb⟩ := HighSources.sparse (by omega) (Seven.width G (q := q) (by omega))
      hz ha ea i (by omega)
    exact ⟨b,hb,eb,by unfold sourceCost; unfold HighSources.cost at cb; omega⟩
  obtain ⟨b,hb,eb,cb⟩ := HighSources.sparse (by omega) hw hz ha ea i hi
  exact ⟨b,hb,eb,by unfold sourceCost; unfold HighSources.cost at cb; omega⟩

theorem small_diagonal (hd : 4 ≤ d) (hz : z ∈ Cycle G d) (ha : a ∈ Graded (G × G) (d+1))
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : a.support.card < minimum d) :
    ∃ b ∈ Graded G (d+1), bd b = z ∧ b.support.card ≤ budget d a.support.card z.support.card := by
  by_cases hs : ∀ i, targetCount d ≤ (sources a i).card
  · by_cases hp : ∀ i, d ≤ (a.support.filter (Layer (side G i) d)).card
    · by_cases h : ∀ i k, 4 ≤ k → k < d → ∃ s ∈ a.support, crossing d k i s
      · exact (hc.not_ge (count_all hd ha h hs hp)).elim
      push Not at h
      obtain ⟨i,k,hk,hk',hm⟩ := h
      obtain ⟨b,hb,eb,cb⟩ := FullFaces.fill (by omega) (by omega) hz ha ea hm
      exact ⟨b,hb,eb,le_max_of_le_right (by unfold sourceCost; omega)⟩
    push Not at hp
    obtain ⟨i,hi⟩ := hp
    obtain ⟨b,hb,eb,cb⟩ := double_diagonal (i := i) (by omega) hz ha ea
      ((panel_count (side G i) (by omega) (graded_le ha)).trans_lt (by omega))
    exact ⟨b,hb,eb,le_max_of_le_left cb⟩
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  obtain ⟨b,hb,eb,cb⟩ := few_sources hd hz ha ea i hi
  exact ⟨b,hb,eb,le_max_of_le_right cb⟩

theorem even_minimum (q : ℕ) :
    minimum (2*q) = 2*(2*q-4) + 3*(max 4 (q+1) + 2*q) := by
  rw [minimum,targetCount,ite_eq_left (even_two_mul q),threshold]
  omega

theorem four_twenty_three (hz : z ∈ Cycle G 4) (ha : a ∈ Graded (G × G) 5)
    (ea : bd a = push (diag G) z - push (MonoidHom.inl G G) z - push (MonoidHom.inr G G) z)
    (hc : a.support.card ≤ 23) :
    ∃ b ∈ Graded G 5, bd b = z ∧ b.support.card ≤ budget 4 a.support.card z.support.card :=
  small_diagonal (by decide) hz ha ea (lt_of_le_of_lt hc (by decide))

#print axioms double_diagonal
#print axioms budget_mono
#print axioms few_sources
#print axioms small_diagonal
#print axioms even_minimum
#print axioms four_twenty_three

end WeightProof.Anchor
