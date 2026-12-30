module

public import BeilinsonSoule.FareyFit
public import BeilinsonSoule.AngleCochain

/-!
A fresh coordinate in several projective charts at once.  All bad
scalars on a line are confined to a finite set as soon as the line
has one good value.  The proof works in any characteristic.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Fresh

variable {F : Type*} [Field F]

/-- A projectivity with the possible pole retained by its denominator. -/
structure Chart (F : Type*) [Field F] where
  a : F
  b : F
  c : F
  d : F
  det : a * d - b * c ≠ 0

namespace Chart

variable (g : Chart F)

def den (x : F) := g.c * x + g.d

def ev (x : F) := (g.a * x + g.b) / g.den x

theorem finite_poles : {x | g.den x = 0}.Finite := by
  apply Set.Subsingleton.finite
  intro x hx y hy
  change g.c * x + g.d = 0 at hx
  change g.c * y + g.d = 0 at hy
  have hc : g.c ≠ 0 := by
    intro h
    have hd : g.d = 0 := by simpa [h] using hx
    exact g.det (by simp [h, hd])
  exact mul_left_cancel₀ hc (add_right_cancel (hx.trans hy.symm))

theorem regular {x : F} {E : Subfield F} (h : g.ev x ∉ E) :
    g.den x ≠ 0 := by
  intro hd
  apply h
  simp [ev, hd]

theorem difference {x y : F} (hx : g.den x ≠ 0) (hy : g.den y ≠ 0) :
    g.ev x - g.ev y =
      (g.a * g.d - g.b * g.c) * (x - y) / (g.den x * g.den y) := by
  unfold ev
  field_simp
  unfold den
  ring

theorem separate {x y : F} (hx : g.den x ≠ 0) (hy : g.den y ≠ 0) (h : x ≠ y) :
    g.ev x ≠ g.ev y := by
  apply sub_ne_zero.mp
  rw [g.difference hx hy]
  exact div_ne_zero (mul_ne_zero g.det (sub_ne_zero.mpr h)) (mul_ne_zero hx hy)

/-- Equality of the two cross ratios, with the two potentially vanishing
denominators retained as explicit factors. -/
theorem cross {x u v w : F} (hx : g.den x ≠ 0) (hu : g.den u ≠ 0)
    (hv : g.den v ≠ 0) (hw : g.den w ≠ 0) :
    (g.ev x - g.ev u) * (g.ev w - g.ev v) * ((x - v) * (w - u)) =
    (g.ev x - g.ev v) * (g.ev w - g.ev u) * ((x - u) * (w - v)) := by
  rw [g.difference hx hu, g.difference hw hv, g.difference hx hv, g.difference hw hu]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem solve (E : Subfield F) {x u v w r : F} (hu : u ∈ E) (hv : v ∈ E)
    (hw : w ∈ E) (hr : r ∈ E) (huv : u ≠ v) (hwv : w ≠ v)
    (h : (x-u)*(w-v) = (x-v)*(w-u)*r) : x ∈ E := by
  let d := (w - v) - (w - u) * r
  have a : (x-v) * d = (u-v)*(w-v) := by
    unfold d
    calc
      _ = (x-v)*(w-v) - (x-v)*(w-u)*r := by ring
      _ = _ := by rw [← h]; ring
  have hd : d ≠ 0 := by
    intro he
    apply mul_ne_zero (sub_ne_zero.mpr huv) (sub_ne_zero.mpr hwv)
    rw [← a, he, mul_zero]
  have hmem : d ∈ E := E.sub_mem (E.sub_mem hw hv) (E.mul_mem (E.sub_mem hw hu) hr)
  have he : x - v = (u-v)*(w-v) / d := (eq_div_iff hd).mpr a
  have hs : x - v ∈ E := by
    rw [he]
    exact E.div_mem (E.mul_mem (E.sub_mem hu hv) (E.sub_mem hw hv)) hmem
  simpa only [sub_add_cancel] using E.add_mem hs hv

theorem interpolate (E : Subfield F) {x u v w : F}
    (hu : g.den u ≠ 0) (hv : g.den v ≠ 0) (hw : g.den w ≠ 0)
    (huv : u ≠ v) (hwv : w ≠ v) (hwu : w ≠ u)
    (eu : u ∈ E) (ev' : v ∈ E) (ew : w ∈ E)
    (fu : g.ev u ∈ E) (fv : g.ev v ∈ E) (fw : g.ev w ∈ E)
    (hx : g.den x ≠ 0) : g.ev x ∈ E ↔ x ∈ E := by
  by_cases hxv : x = v
  · subst x
    exact iff_of_true fv ev'
  have deep := g.cross hx hu hv hw
  have gxv := g.separate hx hv hxv
  have gwu := g.separate hw hu hwu
  constructor
  · intro fx
    apply solve E eu ev' ew (E.div_mem
      (E.mul_mem (E.sub_mem fx fu) (E.sub_mem fw fv))
      (E.mul_mem (E.sub_mem fx fv) (E.sub_mem fw fu))) huv hwv
    rw [← mul_div_assoc]
    apply (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr gxv) (sub_ne_zero.mpr gwu))).mpr
    rw [mul_comm ((x-u)*(w-v)), mul_comm ((x-v)*(w-u))]
    exact deep.symm
  · intro ex
    apply solve E fu fv fw (E.div_mem
      (E.mul_mem (E.sub_mem ex eu) (E.sub_mem ew ev'))
      (E.mul_mem (E.sub_mem ex ev') (E.sub_mem ew eu)))
      (g.separate hu hv huv) (g.separate hw hv hwv)
    rw [← mul_div_assoc]
    exact (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hxv) (sub_ne_zero.mpr hwu))).mpr deep

theorem three {S : Set F} (hs : S.Infinite) :
    ∃ u v w, u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ g.den u ≠ 0 ∧ g.den v ≠ 0 ∧ g.den w ≠ 0 ∧
        u ≠ v ∧ w ≠ v ∧ w ≠ u := by
  have ha := hs.sdiff g.finite_poles
  obtain ⟨v, hv⟩ := ha.nonempty
  obtain ⟨u, hu, huv⟩ := ha.exists_notMem_finite (Set.finite_singleton v)
  obtain ⟨w, hw, hwu⟩ := ha.exists_notMem_finite ((Set.finite_singleton u).insert v)
  exact ⟨u, v, w, hu.1, hv.1, hw.1, hu.2, hv.2, hw.2, huv,
    fun h => hwu (Or.inl h), fun h => hwu (Or.inr h)⟩

/-- On a line over the constants, a single field-avoiding value forces
the full exceptional set to be finite, including every pole. -/
theorem finite_bad {K E : Subfield F} (hKE : K ≤ E)
    {x : F} (hx : x ∈ K) (h : g.ev x ∉ E) :
    {t | t ∈ K ∧ g.ev t ∈ E}.Finite := by
  by_contra nf
  obtain ⟨u,v,w,eu,ev',ew,hu,hv,hw,huv,hwv,hwu⟩ := g.three (Set.not_finite.mp nf)
  apply h
  exact (g.interpolate E hu hv hw huv hwv hwu
    (hKE eu.1) (hKE ev'.1) (hKE ew.1) eu.2 ev'.2 ew.2 (g.regular h)).mpr (hKE hx)

/-- Restrict a chart to the affine line with origin x and slope b. -/
def line (x b : F) (hb : b ≠ 0) : Chart F where
  a := g.a * b
  b := g.a * x + g.b
  c := g.c * b
  d := g.c * x + g.d
  det := by
    convert mul_ne_zero g.det hb using 1
    ring

theorem line_ev (x b : F) (hb : b ≠ 0) (t : F) :
    (g.line x b hb).ev t = g.ev (x + t * b) := by
  simp only [line, ev, den]
  congr 1 <;> ring

theorem good_point {K E : Subfield F} (hK : (K : Set F).Infinite) (hKE : K ≤ E)
    {W : Set F} (hconst : (K : Set F) ⊆ W)
    (hplus : ∀ x ∈ W, x + 1 ∈ W) (hwide : ∃ x ∈ W, x ∉ E) :
    ∃ x ∈ W, g.ev x ∉ E := by
  by_contra! h
  obtain ⟨u,v,w,eu,ev',ew,hu,hv,hw,huv,hwv,hwu⟩ := g.three hK
  have inside : ∀ x ∈ W, g.den x ≠ 0 → x ∈ E := by
    intro x hx hr
    exact (g.interpolate E hu hv hw huv hwv hwu
      (hKE eu) (hKE ev') (hKE ew) (h _ (hconst eu)) (h _ (hconst ev'))
      (h _ (hconst ew)) hr).mp (h _ hx)
  obtain ⟨x, hx, hn⟩ := hwide
  have hp : g.den x = 0 := by
    by_contra he
    exact hn (inside _ hx he)
  have he : g.den (x+1) ≠ 0 := by
    intro hq
    have hc : g.c = 0 := by
      have ha : g.den (x+1) = g.den x + g.c := by unfold den; ring
      rw [hq, hp, zero_add] at ha
      exact ha.symm
    have hd : g.d = 0 := by simpa [den, hc] using hp
    exact g.det (by simp [hc, hd])
  apply hn
  simpa only [add_sub_cancel_right] using E.sub_mem (inside _ (hplus _ hx) he) E.one_mem

end Chart

/-- All charts can be arranged simultaneously on a constant-linear set W. -/
theorem simultaneous {I : Type*} (K : Subfield F) (hK : (K : Set F).Infinite)
    (E : I → Subfield F) (hKE : ∀ i, K ≤ E i) (g : I → Chart F)
    (W : Set F) (hconst : (K : Set F) ⊆ W)
    (hplus : ∀ x ∈ W, x + 1 ∈ W)
    (hline : ∀ x ∈ W, ∀ y ∈ W, ∀ t ∈ K, x + t * (y - x) ∈ W)
    (hwide : ∀ i, ∃ x ∈ W, x ∉ E i) (s : Finset I) :
    ∃ x ∈ W, ∀ i ∈ s, (g i).ev x ∉ E i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, hconst K.zero_mem, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx, hgood⟩ := ih
    obtain ⟨y, hy, hnew⟩ := (g i).good_point hK (hKE i) hconst hplus (hwide i)
    by_cases hxy : y = x
    · subst y
      exact ⟨x, hx, by simpa only [Finset.forall_mem_insert] using And.intro hnew hgood⟩
    have hb := sub_ne_zero.mpr hxy
    let l := fun j => (g j).line x (y-x) hb
    let B : I → Set F := fun j => {t | t ∈ K ∧ (l j).ev t ∈ E j}
    have hf : (⋃ j ∈ (↑(insert i s : Finset I) : Set I), B j).Finite := by
      apply (insert i s : Finset I).finite_toSet.biUnion
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · apply (l j).finite_bad (hKE j) K.one_mem
        simpa [l, Chart.line_ev] using hnew
      · apply (l j).finite_bad (hKE j) K.zero_mem
        simpa [l, Chart.line_ev] using hgood j hj
    obtain ⟨t, ht, havoid⟩ := hK.exists_notMem_finite hf
    refine ⟨_, hline x hx y hy t ht, ?_⟩
    intro j hj hfail
    apply havoid
    apply Set.mem_iUnion₂.mpr
    exact ⟨j, hj, ht, by simpa [l, Chart.line_ev] using hfail⟩

/-- A point in any affine translate and nonzero rescaling of W, with
nonvanishing denominators and values outside the prescribed fields. -/
theorem fresh {I : Type*} (K : Subfield F) (hK : (K : Set F).Infinite)
    (E : I → Subfield F) (hKE : ∀ i, K ≤ E i) (g : I → Chart F)
    (W : Set F) (hconst : (K : Set F) ⊆ W)
    (hplus : ∀ x ∈ W, x + 1 ∈ W)
    (hline : ∀ x ∈ W, ∀ y ∈ W, ∀ t ∈ K, x + t * (y - x) ∈ W)
    (hwide : ∀ i, ∃ x ∈ W, x ∉ E i) (s : Finset I) (a b : F) (hb : b ≠ 0) :
    ∃ t ∈ W, ∀ i ∈ s, (g i).den (a+t*b) ≠ 0 ∧ (g i).ev (a+t*b) ∉ E i := by
  obtain ⟨t, ht, ha⟩ := simultaneous K hK E hKE (fun i => (g i).line a b hb)
    W hconst hplus hline hwide s
  refine ⟨t, ht, ?_⟩
  intro i hi
  have hh := ha i hi
  rw [Chart.line_ev] at hh
  exact ⟨(g i).regular hh, hh⟩

end BeilinsonSoule.Fresh
