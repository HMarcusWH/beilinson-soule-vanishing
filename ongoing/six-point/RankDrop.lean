import SmallBudget
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Exceptional scalar values on a circuit

Keep all three supports fixed. Transport and reflection first separate
distinct scalar values modulo a submodule. On the part that vanishes in
this quotient the circuit equation at the base scalar has trivial kernel.
Interpolation a second time, now at reciprocal differences, separates
the actual cycle vectors. The argument has no scalar height hypothesis.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Elimination Finset
open scoped Classical

namespace SixPoint.RankDrop

section Interpolation

variable {I V : Type*} [AddCommGroup V] [Module ℚ V]

/-- If weighting by distinct nodes preserves a relation modulo `R`, so
does selecting any single term. Multiply by one linear factor per step. -/
private theorem isolate (R : Submodule ℚ V) (x : I → V) (t : I → ℚ)
    (ht : Function.Injective t)
    (step : ∀ (T : Finset I) (f : I → ℚ), (∑ i ∈ T, f i • x i) ∈ R →
      (∑ i ∈ T, (t i * f i) • x i) ∈ R)
    (T : Finset I) (f : I → ℚ) (hf : (∑ i ∈ T, f i • x i) ∈ R) :
    ∀ i ∈ T, f i • x i ∈ R := by
  induction T using Finset.strongInductionOn generalizing f with
  | _ T ih =>
    intro i hi
    by_cases h : ∀ j ∈ T, j = i
    · rwa [sum_eq_single_of_mem i hi (fun j hj hji => (hji (h j hj)).elim)] at hf
    push Not at h
    obtain ⟨j, hj, hji⟩ := h
    let g (k : I) := (t k - t j) * f k
    have hg : (∑ k ∈ T.erase j, g k • x k) ∈ R := by
      rw [sum_erase_eq_sub hj, show g j = 0 by simp [g], zero_smul, sub_zero]
      simp only [g, sub_mul, sub_smul, sum_sub_distrib]
      exact R.sub_mem (step T f hf) (by
        simpa only [smul_sum, mul_smul] using R.smul_mem (t j) hf)
    have h' := ih _ (erase_ssubset hj) g hg i (mem_erase.mpr ⟨hji.symm, hi⟩)
    rw [show g i = _ from rfl, mul_smul] at h'
    exact (R.smul_mem_iff (sub_ne_zero.mpr (ht.ne hji.symm))).mp h'

end Interpolation

variable {I G H : Type} [Group G] [Group H] {d : ℕ} {L J : G →* H}
  {c : ℤ} {z : Chain G} {a : Chain (G × G)} {b : Chain H}

/-- All three supports may shrink and the new coefficients are rational. -/
def On (d : ℕ) (L J : G →* H) (t : ℤ) (z : Chain G) (a : Chain (G × G))
    (b : Chain H) (x : Triple G H) : Prop :=
  Witness d L J t x.1 x.2.1 x.2.2 ∧
    x.1.support ⊆ z.support ∧ x.2.1.support ⊆ a.support ∧ x.2.2.support ⊆ b.support

/-- A nonzero kernel vector on the original slots. -/
def Singular (d : ℕ) (L J : G →* H) (z : Chain G) (a : Chain (G × G))
    (b : Chain H) (t : ℤ) : Prop :=
  ∃ x : Triple G H, On d L J t z a b x ∧ x ≠ 0

variable {t : I → ℤ} {x : I → Triple G H}

private theorem subseq {K : Type} {v : I → Chain K} {y : Chain K}
    (h : ∀ i, (v i).support ⊆ y.support) (T : Finset I) (f : I → ℚ) :
    (∑ i ∈ T, f i • v i).support ⊆ y.support := by
  let U := Finsupp.supported ℚ ℚ (y.support : Set (Slat K))
  have hs : (∑ i ∈ T, f i • v i) ∈ U :=
    U.sum_mem fun i _ => U.smul_mem _ ((Finsupp.mem_supported _ _).mpr (h i))
  exact (Finsupp.mem_supported _ _).mp hs

private theorem exterior (hx : ∀ i, On d L J (t i) z a b (x i))
    (T : Finset I) (f : I → ℚ) :
    push J (∑ i ∈ T, ((t i : ℚ) * f i) • (x i).1) =
      push L (∑ i ∈ T, f i • (x i).1) - bd (∑ i ∈ T, f i • (x i).2.2) := by
  rw [map_sum, map_sum, map_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_smul, map_smul, map_smul, (hx i).1.2.2.2.2.2, smul_sub, sub_sub_cancel,
    mul_comm, mul_smul]

private theorem recombine (hx : ∀ i, On d L J (t i) z a b (x i))
    (T : Finset I) (f : I → ℚ)
    (he : ∑ i ∈ T, (((t i : ℚ) - c) * f i) • (x i).1 = 0) :
    On d L J c z a b (∑ i ∈ T, f i • (x i).1,
      ∑ i ∈ T, f i • (x i).2.1, ∑ i ∈ T, f i • (x i).2.2) := by
  refine ⟨⟨(Graded ..).sum_mem fun i _ => (Graded ..).smul_mem _ (hx i).1.1,
    (Graded ..).sum_mem fun i _ => (Graded ..).smul_mem _ (hx i).1.2.1,
    (Graded ..).sum_mem fun i _ => (Graded ..).smul_mem _ (hx i).1.2.2.1, ?_, ?_, ?_⟩,
    subseq (fun i => (hx i).2.1) T f, subseq (fun i => (hx i).2.2.1) T f,
    subseq (fun i => (hx i).2.2.2) T f⟩
  · rw [map_sum]
    exact sum_eq_zero fun i _ => by rw [map_smul, (hx i).1.2.2.2.1, smul_zero]
  · rw [map_sum, map_sum, map_sum, map_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [map_smul, map_smul, map_smul, map_smul, (hx i).1.2.2.2.2.1, smul_sub, smul_sub]
  · have eq : ∑ i ∈ T, ((t i : ℚ) * f i) • (x i).1 =
        (c : ℚ) • ∑ i ∈ T, f i • (x i).1 := by
      simpa only [smul_sum, sub_mul, sub_smul, sum_sub_distrib, sub_eq_zero, mul_smul] using he
    have e := exterior hx T f
    rw [eq, map_smul] at e
    rw [e, sub_sub_cancel]

variable {R : Submodule ℚ (Chain G)} {S : Submodule ℚ (Chain H)}

private theorem collapse (hc : Circuit d L J c z a b) (hn : z ∉ R)
    {p : Triple G H} (hp : On d L J c z a b p) (hr : p.1 ∈ R) : p = 0 := by
  obtain ⟨q, hq⟩ := hc _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have he : p = q • (z,a,b) := hq
  rw [he, Prod.smul_fst] at hr
  by_cases e : q = 0
  · rw [he, e, zero_smul]
  exact (hn ((R.smul_mem_iff e).mp hr)).elim

private theorem moments (bound : Boundary H d ≤ S) (transport : ∀ y ∈ R, push L y ∈ S)
    (reflect : ∀ y ∈ Primitive G d, push J y ∈ S → y ∈ R)
    (hx : ∀ i, On d L J (t i) z a b (x i))
    (T : Finset I) (f : I → ℚ) (hf : (∑ i ∈ T, f i • (x i).1) ∈ R) :
    (∑ i ∈ T, ((t i : ℚ) * f i) • (x i).1) ∈ R := by
  apply reflect
  · apply (Primitive G d).sum_mem
    intro i _
    obtain ⟨hz, ha, _, ec, ea, _⟩ := (hx i).1
    exact (Primitive ..).smul_mem _ ⟨⟨hz, ec⟩, _, ha, ea⟩
  rw [exterior hx]
  exact S.sub_mem (transport _ hf) (bound ⟨_, (Graded H (d+1)).sum_mem fun i _ =>
    (Graded ..).smul_mem _ (hx i).1.2.2.1, rfl⟩)

/-- Even when some alternative witnesses are trivial in the quotient,
their actual cycles at distinct parameters are linearly independent. -/
theorem independent (R : Submodule ℚ (Chain G)) (S : Submodule ℚ (Chain H))
    (bound : Boundary H d ≤ S) (transport : ∀ y ∈ R, push L y ∈ S)
    (reflect : ∀ y ∈ Primitive G d, push J y ∈ S → y ∈ R)
    (hc : Circuit d L J c z a b) (hn : z ∉ R)
    (ht : Function.Injective t) (hx : ∀ i, On d L J (t i) z a b (x i))
    (ne : ∀ i, x i ≠ 0) : LinearIndependent ℚ (fun i => (x i).1) := by
  have inj : Function.Injective (fun i => (t i : ℚ)) :=
    fun _ _ e => ht (Int.cast_injective e)
  let r (i : I) := ((t i : ℚ) - c)⁻¹
  have ir : Function.Injective r :=
    fun _ _ e => inj (sub_left_inj.mp (inv_inj.mp e))
  have step (T : Finset I) (f : I → ℚ) (hf : (∑ i ∈ T, f i • (x i).1) ∈
      (⊥ : Submodule ℚ (Chain G))) :
      (∑ i ∈ T, (r i * f i) • (x i).1) ∈ (⊥ : Submodule ℚ (Chain G)) := by
    rw [Submodule.mem_bot] at hf ⊢
    have hi := isolate R (fun i => (x i).1) _ inj (moments bound transport reflect hx)
      T f (by rw [hf]; exact R.zero_mem)
    have hsum : ∑ i ∈ T, (((t i : ℚ) - c) * (r i * f i)) • (x i).1 = 0 := by
      refine Eq.trans (sum_congr rfl fun i h => ?_) hf
      by_cases e : t i = c
      · have ef : f i = 0 := by
          by_contra he
          exact ne i (collapse hc hn (e ▸ hx i) ((R.smul_mem_iff he).mp (hi i h)))
        rw [ef, mul_zero, mul_zero]
      have hne : (t i : ℚ) - c ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne e)
      rw [← mul_assoc, show ((t i : ℚ) - c) * r i = 1 from mul_inv_cancel₀ hne, one_mul]
    have hr : (∑ i ∈ T, (r i * f i) • (x i).1) ∈ R :=
      R.sum_mem fun i h => by rw [mul_smul]; exact R.smul_mem _ (hi i h)
    exact congrArg Prod.fst (collapse hc hn (recombine hx T _ hsum) hr)
  apply linearIndependent_iff'.mpr
  intro T f hf i hi
  have h := isolate ⊥ (fun i => (x i).1) r ir step T f (by rw [Submodule.mem_bot]; exact hf) i hi
  rw [Submodule.mem_bot] at h
  refine (smul_eq_zero.mp h).resolve_right fun he => ne i ?_
  have hi' : On d L J c z a b (x i) := by
    obtain ⟨⟨gz, ga, gb, ez, ea, eb⟩, sub⟩ := hx i
    exact ⟨⟨gz, ga, gb, ez, ea, by simpa only [he, map_zero, smul_zero] using eb⟩, sub⟩
  exact collapse hc hn hi' (he.symm ▸ R.zero_mem)

/-- Any set of coordinates which detects cycles in the original support
gives a dimension bound on the number of exceptional parameters. -/
theorem count (R : Submodule ℚ (Chain G)) (S : Submodule ℚ (Chain H))
    (bound : Boundary H d ≤ S) (transport : ∀ y ∈ R, push L y ∈ S)
    (reflect : ∀ y ∈ Primitive G d, push J y ∈ S → y ∈ R)
    (hc : Circuit d L J c z a b) (hn : z ∉ R)
    (U : Finset (Slat G))
    (detect : ∀ y ∈ Cycle G d, y.support ⊆ z.support → (∀ j ∈ U, y j = 0) → y = 0)
    (T : Finset ℤ) (ht : ∀ i ∈ T, Singular d L J z a b i) : T.card ≤ U.card := by
  have ex (i : T) : ∃ v, On d L J i.val z a b v ∧ v ≠ 0 := ht i i.prop
  choose v hv nv using ex
  have hi := independent R S bound transport reflect hc hn Subtype.val_injective hv nv
  let w (i : T) (j : U) := (v i).1 j.val
  have hw : LinearIndependent ℚ w := by
    apply linearIndependent_iff'.mpr
    intro D f hf
    apply (linearIndependent_iff'.mp hi) D f
    apply detect
    · exact (Cycle G d).sum_mem fun i _ =>
        (Cycle G d).smul_mem _ ⟨(hv i).1.1, (hv i).1.2.2.2.1⟩
    · exact subseq (fun i => (hv i).2.1) D f
    intro j hj
    have e := congrFun hf ⟨j, hj⟩
    simpa only [w, sum_apply, Pi.smul_apply, Pi.zero_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply] using e
  simpa only [Module.finrank_pi, Fintype.card_coe] using hw.fintype_card_le_finrank

/-- All exceptional integers form a finite set. In positive even degree
one coordinate can be deleted since a single simplex is never a cycle. -/
theorem exceptional (R : Submodule ℚ (Chain G)) (S : Submodule ℚ (Chain H))
    (bound : Boundary H d ≤ S) (transport : ∀ y ∈ R, push L y ∈ S)
    (reflect : ∀ y ∈ Primitive G d, push J y ∈ S → y ∈ R)
    (hc : Circuit d L J c z a b) (hn : z ∉ R) :
    ∃ T : Finset ℤ, (∀ t, t ∈ T ↔ Singular d L J z a b t) ∧
      T.card ≤ z.support.card ∧ (0 < d → Even d → T.card < z.support.card) := by
  have size := count R S bound transport reflect hc hn z.support (by
    intro y _ h hy
    ext j
    rw [Finsupp.zero_apply]
    by_contra he
    exact he (hy j (h (Finsupp.mem_support_iff.mpr he))))
  have fin : {t | Singular d L J z a b t}.Finite := by
    by_contra hf
    obtain ⟨T, ht, he⟩ := (Set.not_finite.mp hf).exists_subset_card_eq (z.support.card + 1)
    have := size T (fun _ hi => ht hi)
    omega
  have ht (i) (hi : i ∈ fin.toFinset) : Singular d L J z a b i := fin.mem_toFinset.mp hi
  refine ⟨fin.toFinset, fun _ => fin.mem_toFinset, size _ ht, ?_⟩
  intro hd he
  have nz : z ≠ 0 := fun h => hn (h.symm ▸ R.zero_mem)
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr nz
  refine lt_of_le_of_lt (count R S bound transport reflect hc hn (z.support.erase j) ?_ _ ht)
    (card_lt_card (erase_ssubset hj))
  intro y hy sub hzero
  by_contra ny
  have hsub : y.support ⊆ {j} := by
    intro i hi
    apply mem_singleton.mpr
    by_contra hne
    exact Finsupp.mem_support_iff.mp hi (hzero i (mem_erase.mpr ⟨hne, sub hi⟩))
  have hsmall := card_le_card hsub
  rw [card_singleton] at hsmall
  have := SmallBudget.cycle_support hd he hy.1 hy.2 ny
  omega

#print axioms independent
#print axioms count
#print axioms exceptional

end SixPoint.RankDrop
