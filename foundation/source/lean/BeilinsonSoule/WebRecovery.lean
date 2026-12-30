module

public import BeilinsonSoule.WebJets
public import BeilinsonSoule.CoverFresh

/-!
Recovering the ordinary five arguments from the two basic logarithmic
ratios.  These conclusions use the displayed slope equalities of the
configuration.  All denominators of the recovered arguments are controlled.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Web

variable {F : Type*} [Field F]

def flip (u : F) := u / (u - 1)

theorem flip_zero {u : F} (h : flip u ≠ 0) : u ≠ 0 := by
  intro he
  simp [flip, he] at h

theorem flip_regular {u : F} (h : u ≠ 1) : flip u ≠ 1 := by
  have hn := sub_ne_zero.mpr h
  intro he
  have hu : u = u - 1 := by simpa using (div_eq_iff hn).mp he
  exact one_ne_zero (sub_eq_self.mp hu.symm)

theorem flip_involutive {u : F} (h : u ≠ 1) : flip (flip u) = u := by
  have hn := sub_ne_zero.mpr h
  apply (div_eq_iff (sub_ne_zero.mpr (flip_regular h))).mpr
  unfold flip
  field_simp
  ring

theorem recover_field (L : Subfield F) {u : F} (h : u ≠ 1) (hl : flip u ∈ L) :
    u ∈ L := by
  have hm : flip (flip u) ∈ L := L.div_mem hl (L.sub_mem hl L.one_mem)
  rwa [flip_involutive h] at hm

theorem flip_inj {a b : F} (ha : a ≠ 1) (hb : b ≠ 1) (e : flip a = flip b) :
    a = b := by
  rw [← flip_involutive ha, e, flip_involutive hb]

/-- Recover the relation on the first two ratios, keeping also the
denominator constraints on the other three arguments. -/
theorem recover {a b s t : F}
    (az : a ≠ 0) (bz : b ≠ 0) (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (hs : s = t*a) (ht : 1-s = (1-t)*b) :
    let x := flip a
    let y := flip b
    x ≠ 0 ∧ y ≠ 0 ∧ x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y ∧
    x/y ≠ 1 ∧ (1-x)/(1-y) ≠ 1 ∧ x*(1-y)/(y*(1-x)) ≠ 1 ∧
    flip (x/y) = s ∧ flip ((1-x)/(1-y)) = t ∧
    flip (x*(1-y)/(y*(1-x))) = s/(1-b) := by
  let x := flip a
  let y := flip b
  have hx : x ≠ 0 := div_ne_zero az (sub_ne_zero.mpr ha)
  have hy : y ≠ 0 := div_ne_zero bz (sub_ne_zero.mpr hb)
  have h1x : x ≠ 1 := flip_regular ha
  have h1y : y ≠ 1 := flip_regular hb
  have hxy : x ≠ y := fun e => hab (flip_inj ha hb e)
  have hx' : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm h1x)
  have hy' : 1-y ≠ 0 := sub_ne_zero.mpr (Ne.symm h1y)
  have h3 : x/y ≠ 1 := by
    intro he
    exact hxy (by simpa using (div_eq_iff hy).mp he)
  have h4 : (1-x)/(1-y) ≠ 1 := by
    intro he
    have hu : 1-x = 1-y := by simpa using (div_eq_iff hy').mp he
    exact hxy (sub_right_inj.mp hu)
  have h5 : x*(1-y)/(y*(1-x)) ≠ 1 := by
    intro he
    have hu : x*(1-y) = y*(1-x) := by simpa using (div_eq_iff (mul_ne_zero hy hx')).mp he
    exact hxy (by linear_combination hu)
  refine ⟨hx,hy,h1x,h1y,hxy,h3,h4,h5,?_⟩
  have hsum : t * (a-b) = 1-b := by linear_combination -hs - ht
  have hte : t = (1-b)/(a-b) := (eq_div_iff (sub_ne_zero.mpr hab)).mpr hsum
  have ha' := sub_ne_zero.mpr ha
  have hb' := sub_ne_zero.mpr hb
  have hab' := sub_ne_zero.mpr hab
  have hb1 := sub_ne_zero.mpr (Ne.symm hb)
  constructor
  · apply (div_eq_iff (sub_ne_zero.mpr h3)).mpr
    rw [hs, hte]
    change x/y = (1-b)/(a-b) * a * (x/y - 1)
    field_simp
    unfold x y flip
    field_simp
    ring
  constructor
  · apply (div_eq_iff (sub_ne_zero.mpr h4)).mpr
    rw [hte]
    change (1-x)/(1-y) = (1-b)/(a-b) * ((1-x)/(1-y) - 1)
    field_simp
    unfold x y flip
    field_simp
    ring
  · apply (div_eq_iff (sub_ne_zero.mpr h5)).mpr
    rw [hs, hte]
    change x*(1-y)/(y*(1-x)) = (1-b)/(a-b) * a / (1-b) * (x*(1-y)/(y*(1-x)) - 1)
    field_simp
    unfold x y flip
    field_simp
    ring

end BeilinsonSoule.Web
