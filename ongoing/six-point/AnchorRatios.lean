import AnchorCore

/-!
Right translations that miss exactly one vertex. If every vertex can
be the exceptional one, the full difference set is a subgroup of order
at most one more than the size of the original set.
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

def Misses (S : Finset H) (v g : H) : Prop :=
  v*g ∉ S ∧ ∀ x ∈ S, x ≠ v → x*g ∈ S

def Ratio (S : Finset H) (g : H) : Prop := ∃ x ∈ S, x*g ∈ S

theorem ratio_inverse {g : H} (h : Ratio S g) : Ratio S g⁻¹ := by
  obtain ⟨x,hx,hx'⟩ := h
  exact ⟨_,hx',by simpa only [mul_inv_cancel_right] using hx⟩

theorem misses_separate {f : H → H} (h : ∀ v ∈ S, Misses S v (f v)) :
    Set.InjOn f (↑S : Set H) := by
  intro u hu v hv e
  by_contra hn
  have hh := (h v hv).2 u hu hn
  rw [← e] at hh
  exact (h u hu).1 hh

/-- At each base point the other exceptional vertices exhaust all
other possible destinations. This avoids any small-doubling assumption. -/
theorem exhaust {f : H → H} (h : ∀ v ∈ S, Misses S v (f v)) {x : H} (hx : x ∈ S) :
    (S.erase x).image (fun v => x * f v) = S.erase x := by
  have inj : Set.InjOn (fun v => x * f v) (↑(S.erase x) : Set H) := by
    intro v hv u hu e
    exact misses_separate h (Finset.mem_of_mem_erase hv) (Finset.mem_of_mem_erase hu)
      (mul_left_cancel e)
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injOn inj])
  intro a ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hv
  refine Finset.mem_erase.mpr ⟨fun he => (h v hv).1 ?_,(h v hv).2 x hx hne.symm⟩
  have eq : f v = 1 := mul_left_cancel (he.trans (mul_one x).symm)
  rwa [eq,mul_one]

theorem ratio_mem {f : H → H} (h : ∀ v ∈ S, Misses S v (f v)) {g : H}
    (hg : Ratio S g) : g ∈ insert (1 : H) (S.image f) := by
  rw [Finset.mem_insert]
  by_cases hn : g = 1
  · exact .inl hn
  obtain ⟨x,hx,hg⟩ := hg
  have ht : x*g ∈ S.erase x := Finset.mem_erase.mpr
    ⟨fun eq => hn (mul_left_cancel (eq.trans (mul_one x).symm)),hg⟩
  rw [← exhaust h hx] at ht
  obtain ⟨v,hv,e⟩ := Finset.mem_image.mp ht
  exact .inr (Finset.mem_image.mpr ⟨v,Finset.mem_of_mem_erase hv,mul_left_cancel e⟩)

private theorem omit_one (hs : 3 ≤ S.card) {f : H → H}
    (h : ∀ v ∈ S, Misses S v (f v)) {g : H} (hg : Ratio S g) :
    ∃ v, ∀ x ∈ S, x ≠ v → x*g ∈ S := by
  rcases Finset.mem_insert.mp (ratio_mem h hg) with rfl | hm
  · obtain ⟨v,_⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact ⟨v,fun _ hx _ => by rwa [mul_one]⟩
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
  exact ⟨v,(h v hv).2⟩

theorem finite_ratios (hs : 3 ≤ S.card) (h : ∀ v ∈ S, ∃ g, Misses S v g) :
    ∃ U : Subgroup H, ∃ _ : Fintype U, Fintype.card U ≤ S.card+1 ∧
      ∀ a ∈ S, ∀ b ∈ S, a⁻¹*b ∈ U := by
  choose! f hf using h
  have mul {g k : H} (hg : Ratio S g) (hk : Ratio S k) : Ratio S (g*k) := by
    obtain ⟨u,hu⟩ := omit_one hs hf (ratio_inverse hg)
    obtain ⟨v,hv⟩ := omit_one hs hf hk
    obtain ⟨x,hx,hne⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({u,v} : Finset H).card < S.card from lt_of_le_of_lt Finset.card_le_two hs)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hne
    exact ⟨_,hu x hx hne.1,by simpa only [← mul_assoc,inv_mul_cancel_right] using hv x hx hne.2⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let U : Subgroup H :=
    { carrier := {g | Ratio S g}
      one_mem' := ⟨x,hx,by rwa [mul_one]⟩
      mul_mem' := mul
      inv_mem' := ratio_inverse }
  let R := insert (1 : H) (S.image f)
  let i : U → ↥R := fun g => ⟨g.val,ratio_mem hf g.prop⟩
  have hi : Function.Injective i := fun _ _ he => Subtype.ext (congrArg (fun r : ↥R => r.val) he)
  let _ := Fintype.ofInjective i hi
  refine ⟨U,inferInstance,(Fintype.card_le_of_injective i hi).trans ?_,fun a ha b hb =>
    ⟨a,ha,by rwa [mul_inv_cancel_left]⟩⟩
  rw [Fintype.card_coe]
  exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le _)

#print axioms ratio_inverse
#print axioms misses_separate
#print axioms exhaust
#print axioms ratio_mem
#print axioms finite_ratios

end WeightProof.Anchor
