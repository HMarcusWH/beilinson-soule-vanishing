import OrderedCoordinates

/-!
Cancellation at every deletion determines all signs and the parity of the number of positions.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Trades

/- Reindex balanced sums by the proper nonempty cuts. All shifts can be discarded after testing a single deletion. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}

variable {r : Finset I → I → G} {p q : I → G}
variable {w : (I → G) → ℚ} {u : G} {f : Finset I → ℚ}

def Clean (p q : I → G) (f : Finset I → ℚ) : Prop :=
  ∀ (i : I) (y : I → G), (∑ S ∈ cuts I,
    if ∃ v, Away i y (corner p q S) v then f S else 0) = 0

theorem clean [DecidableEq G] (hw : Balanced X w)
    (hr : Charts r p q) (hx : (cuts I).image r = X)
    (hi : Set.InjOn r (cuts I : Set (Finset I))) : Clean p q (w ∘ r) := by
  intro i y
  have he := hw i y
  rw [← hx,Finset.sum_image hi] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro S hs
  obtain ⟨v,hv⟩ := hr S hs
  have hh : (∃ u, Away i y (corner p q S) u) ↔ (∃ u, Away i y (r S) u) := by
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨u*v,fun j hj => by rw [hv,hu j hj,mul_assoc]⟩
    · rintro ⟨u,hu⟩
      refine ⟨u*v⁻¹,fun j hj => ?_⟩
      rw [← mul_assoc,← hu j hj,hv,mul_inv_cancel_right]
  simp only [hh,Function.comp_apply]

omit [Fintype I] in
theorem no_flip (hu : ∀ i, p i = q i * u) (ht : u * u ≠ 1)
    {v : G} (h : Away i (corner p q S) (corner p q T) v)
    {a b : I} (ha : a ∈ S) (hai : a ≠ i) (hb : b ∉ S) (hbi : b ≠ i) :
    v = 1 := by
  have h1 := h a hai
  have h2 := h b hbi
  by_cases hat : a ∈ T
  · have he : p a = p a * v := by simpa [corner,ha,hat] using h1
    exact mul_left_cancel (a := p a) (he.symm.trans (mul_one _).symm)
  by_cases hbt : b ∈ T
  · have he : q b * u = q b * v := by simpa [corner,hb,hbt,hu] using h2
    have hh := mul_left_cancel he
    subst v
    have he' : q a = q a * (u*u) := by simpa [corner,ha,hat,hu,mul_assoc] using h1
    exact (ht (mul_left_cancel (a := q a) (he'.symm.trans (mul_one _).symm))).elim
  have he : q b = q b * v := by simpa [corner,hb,hbt] using h2
  exact mul_left_cancel (a := q b) (he.symm.trans (mul_one _).symm)

end

/- Adjacent nonconstant cube vertices have opposite coefficients. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}

variable {r : Finset I → I → G} {p q : I → G}
variable {w : (I → G) → ℚ} {u : G} {f : Finset I → ℚ}

theorem pair_zero (hc : Clean p q f) (i : I) (hs : S ∈ cuts I) (ht : T ∈ cuts I)
    (hne : S ≠ T) (h : ∃ v, Away i (corner p q S) (corner p q T) v)
    (hu : ∀ U ∈ cuts I, ∀ v, Away i (corner p q S) (corner p q U) v → U = S ∨ U = T) :
    f S + f T = 0 := by
  let Y : Finset (Finset I) := {S,T}
  have hy : Y ⊆ cuts I := by
    intro R hR
    simp only [Y,Finset.mem_insert,Finset.mem_singleton] at hR
    rcases hR with rfl | rfl
    · exact hs
    · exact ht
  have he := hc i (corner p q S)
  rw [← Finset.sum_subset hy] at he
  · have hh : ∃ v, Away i (corner p q S) (corner p q S) v :=
      ⟨1,by intro j _; simp⟩
    simpa [Y,hne,hh,h] using he
  · intro U hU hno
    apply ite_eq_right
    rintro ⟨v,hv⟩
    exact hno (by simpa [Y] using hu U hU v hv)

theorem adjacent (hc : Clean p q f) (hu : ∀ j, p j = q j * u)
    (ht : u * u ≠ 1) (hi : i ∉ S) (hs : S ∈ cuts I) (he : insert i S ∈ cuts I) :
    f S + f (insert i S) = 0 := by
  obtain ⟨a,ha⟩ := (mem_cuts.mp hs).1
  obtain ⟨b,hb⟩ := (mem_cuts.mp he).2
  simp only [Finset.mem_insert,not_or] at hb
  refine pair_zero hc i hs he (fun e => hi (e.symm ▸ Finset.mem_insert_self i S))
    ⟨1,fun j hj => by simp [corner,hj]⟩ ?_
  intro U _ v hv
  have hn := no_flip hu ht hv ha (fun e => hi (e ▸ ha)) hb.2 hb.1
  subst v
  have hh (j : I) (hj : j ≠ i) : j ∈ U ↔ j ∈ S := by
    have hv' : corner p q U j = corner p q S j := by simpa using hv j hj
    have hn' : p j ≠ q j := by
      intro hq
      have hh := mul_left_cancel (a := q j) ((hu j).symm.trans (hq.trans (mul_one _).symm))
      exact ht (by rw [hh,mul_one])
    by_cases h : j ∈ U <;> by_cases k : j ∈ S <;>
      simp [corner,h,k,hn',Ne.symm hn'] at hv' ⊢
  by_cases h : i ∈ U
  · right
    ext j
    by_cases hj : j = i
    · subst j; simp [h]
    · simp [hj,hh j hj]
  · left
    ext j
    by_cases hj : j = i
    · subst j; simp [h,hi]
    · exact hh _ hj

end

/- The singleton and its complement also carry opposite coefficients. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}

variable {r : Finset I → I → G} {p q : I → G}
variable {w : (I → G) → ℚ} {u : G} {f : Finset I → ℚ}

omit [Group G] in
theorem single_cut (h4 : 4 ≤ Fintype.card I) (i : I) :
    ({i} : Finset I) ∈ cuts I ∧ (Finset.univ.erase i) ∈ cuts I := by
  obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i} : Finset I)) (t := Finset.univ) (by simp; omega)
  exact ⟨mem_cuts.mpr ⟨Finset.singleton_nonempty _,l,hl⟩,
    mem_cuts.mpr ⟨⟨l,by simpa using hl⟩,i,by simp⟩⟩

theorem opposite (h4 : 4 ≤ Fintype.card I) (hc : Clean p q f)
    (hu : ∀ j, p j = q j * u) (ht : u ≠ 1) (i : I) :
    f {i} + f (Finset.univ.erase i) = 0 := by
  obtain ⟨hs,he⟩ := single_cut h4 i
  refine pair_zero hc i hs he (fun e => Finset.notMem_erase i _ (e ▸ Finset.mem_singleton_self i))
    ⟨u,fun j hj => by simp [corner,hj,hu]⟩ ?_
  intro U hU v hv
  have hh (j : I) (hj : j ≠ i) : (if j ∈ U then u else (1:G)) = v := by
    apply mul_left_cancel (a := q j)
    by_cases h : j ∈ U <;> simpa [corner,h,hj,hu] using hv j hj
  by_cases hv' : v = 1
  · left
    have hu' (j : I) (hj : j ∈ U) : j = i := by
      by_contra hn
      exact ht (by simpa [hj,hv'] using hh j hn)
    obtain ⟨k,hk⟩ := (mem_cuts.mp hU).1
    have he' := hu' k hk
    subst k
    ext j
    rw [Finset.mem_singleton]
    exact ⟨hu' j,fun h => h.symm ▸ hk⟩
  · right
    have hu' (j : I) (hj : j ≠ i) : j ∈ U := by
      by_contra hn
      exact hv' (by simpa [hn] using (hh j hj).symm)
    obtain ⟨k,hk⟩ := (mem_cuts.mp hU).2
    have he' : k = i := by by_contra hn; exact hk (hu' k hn)
    subst k
    ext j
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    exact ⟨fun h e => hk (e ▸ h),hu' j⟩

end

/- A single rational coefficient determines the weights on every nonconstant vertex. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


def Alternates (f : Finset I → ℚ) : Prop :=
  ∀ i S, i ∉ S → S ∈ cuts I → insert i S ∈ cuts I → f S + f (insert i S) = 0

variable {f : Finset I → ℚ}

theorem singleton_equal (h4 : 4 ≤ Fintype.card I) (h : Alternates f) (i j : I) :
    f {i} = f {j} := by
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i,j} : Finset I)) (t := Finset.univ) (by
      have := Finset.card_insert_le i ({j} : Finset _)
      simp only [Finset.card_univ,Finset.card_singleton] at *
      omega)
  have he : ({i,j} : Finset I) ∈ cuts I := mem_cuts.mpr ⟨⟨i,by simp⟩,k,hk⟩
  have h1 := h i {j} (by simpa using hij) (single_cut h4 j).1 he
  rw [Finset.pair_comm] at he h1
  have h2 := h j {i} (by simpa using Ne.symm hij) (single_cut h4 i).1 he
  exact add_right_cancel (h2.trans h1.symm)

theorem alternating (h4 : 4 ≤ Fintype.card I) (h : Alternates f) (i : I)
    (S : Finset I) (hs : S ∈ cuts I) : f S = (-1:ℚ)^S.card * (-f {i}) := by
  induction S using Finset.induction_on with
  | empty => exact ((mem_cuts.mp hs).1.ne_empty rfl).elim
  | @insert j S hj ih =>
    by_cases h0 : S = ∅
    · subst S; simpa using singleton_equal h4 h j i
    obtain ⟨k,hk⟩ := (mem_cuts.mp hs).2
    have hc : S ∈ cuts I := mem_cuts.mpr
      ⟨Finset.nonempty_iff_ne_empty.mpr h0,k,fun hm => hk (Finset.mem_insert_of_mem hm)⟩
    rw [eq_neg_of_add_eq_zero_right (h j S hj hc hs),ih hc,
      Finset.card_insert_of_notMem hj,pow_succ]
    ring

end

/- Only odd numbers of slots can attain the bound. The two missing terms then cancel after translation. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}

variable {r : Finset I → I → G} {p q : I → G}
variable {w : (I → G) → ℚ} {u : G} {f : Finset I → ℚ}

theorem parity (h4 : 4 ≤ Fintype.card I) (hc : Clean p q f)
    (hu : ∀ j, p j = q j * u) (ht : u * u ≠ 1)
    (hs : ∀ S ∈ cuts I, f S ≠ 0) :
    Odd (Fintype.card I) ∧ ∃ c : ℚ, ∀ S ∈ cuts I, f S = (-1:ℚ)^S.card * c := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  have he : Alternates f := fun _ _ => adjacent hc hu ht
  refine ⟨?_, -f {i},alternating h4 he i⟩
  have hn : u ≠ 1 := fun h => ht (by rw [h,mul_one])
  have ho := opposite h4 hc hu hn i
  rw [alternating h4 he i _ (single_cut h4 i).2,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at ho
  rcases Nat.even_or_odd (Fintype.card I - 1) with h | h
  · obtain ⟨k,hk⟩ := h
    exact ⟨k,by omega⟩
  · rw [h.neg_one_pow,neg_one_mul,neg_neg] at ho
    exact (hs _ (single_cut h4 i).1 (by linarith)).elim

variable [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]

omit [Fintype I] [DecidableEq I] in
theorem no_square (hu : u ≠ 1) : u*u ≠ 1 := by
  rcases lt_or_gt_of_ne hu with h | h
  · have hh := mul_lt_mul_of_lt_of_lt h h
    rw [one_mul] at hh
    exact hh.ne
  · have hh := mul_lt_mul_of_lt_of_lt h h
    rw [one_mul] at hh
    exact hh.ne'

end

#print axioms clean
#print axioms no_flip
#print axioms pair_zero
#print axioms adjacent
#print axioms single_cut
#print axioms opposite
#print axioms singleton_equal
#print axioms alternating
#print axioms parity
#print axioms no_square

end WeightProof.Trades
