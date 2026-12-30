module

public import BeilinsonSoule.ProjectiveCochains

/-!
One coboundary simultaneously kills a family of five-point values.
The correction is zero on every algebraic cross ratio.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Farey

variable {F : Type*} [Field F]

def fixed (t : Five F) (x : F) := t none (some 0) (some 1) (some x) (some x⁻¹)

theorem IsFive.exchange {t : Five F} (h : IsFive t) (a b c d e : Option F) :
    t d e c a b = t a b c d e := by
  calc
    _ = -t d c e a b := h.second ..
    _ = t d c a e b := by rw [h.third d c a e b,neg_neg]
    _ = -t d c a b e := h.last ..
    _ = t c d a b e := by rw [h.first c d a b e,neg_neg]
    _ = -t c a d b e := h.second ..
    _ = t c a b d e := by rw [h.third c a b d e,neg_neg]
    _ = -t a c b d e := h.first ..
    _ = t a b c d e := by rw [h.second a b c d e,neg_neg]

variable [CharZero F]

theorem IsFive.symmetries {t : Five F} (h : IsFive t) : Symmetries (fixed t) := by
  constructor
  · intro x hx
    have ne : x^2 ≠ 1 := fun e => hx.pow (by decide : 0 < 2) (by rw [e]; exact isAlgebraic_one)
    let m : Mob F := ⟨x,1,1,x,by simpa [sq,sub_ne_zero] using ne⟩
    have z := hx.ne_zero
    have n : x+1 ≠ 0 := by
      intro e
      exact hx (by rw [show x = -1 by linear_combination e]; exact isAlgebraic_one.neg)
    have j : (-x)⁻¹ + x ≠ 0 := by
      intro e
      rw [inv_neg] at e
      apply ne
      have a : x = x⁻¹ := by linear_combination e
      calc
        x^2 = x * x⁻¹ := (sq x).trans (congrArg (x * ·) a)
        _ = 1 := mul_inv_cancel₀ z
    have e1 : m.act none = some x := by simp [m,Mob.act,Mob.num,Mob.den,top,bot]
    have e2 : m.act (some 0) = some x⁻¹ := by simp [m,Mob.act,Mob.num,Mob.den,top,bot,z]
    have e3 : m.act (some 1) = some 1 := by
      simp [m,Mob.act,Mob.num,Mob.den,top,bot,add_comm 1 x,n]
    have e4 : m.act (some (-x)) = none := by simp [m,Mob.act,Mob.den,top,bot]
    have e5 : m.act (some (-x)⁻¹) = some 0 := by
      have u : x * (-x)⁻¹ + 1 = 0 := by rw [inv_neg,mul_neg,mul_inv_cancel₀ z,neg_add_cancel]
      simp only [Mob.act,Mob.den,Mob.num,top,bot,m,one_mul,mul_one,j,u,ite_false,zero_div]
    unfold fixed
    rw [← h.inv m none (some 0) (some 1) (some (-x)) (some (-x)⁻¹),e1,e2,e3,e4,e5]
    exact h.exchange ..
  · intro x _
    unfold fixed
    rw [inv_inv]
    exact h.last ..

omit [CharZero F] in
theorem five_terms (c : F → ℚ) (hi : ∀ x, c x⁻¹ = -c x) (x y : F) :
    delta (quad c) none (some 0) (some 1) (some x) (some y) =
      c x - c y + c (y/x) - c (y*(1-x)/(x*(1-y))) + c ((1-x)/(1-y)) := by
  have a : cr (some 0) (some 1) (some x) (some y) = (y*(1-x)/(x*(1-y)))⁻¹ := by
    simp [cr,det,top,bot,inv_div]
  have b : cr none (some 1) (some x) (some y) = ((1-x)/(1-y))⁻¹ := by
    simp [cr,det,top,bot,inv_div]
  have t (r s : F) : cr none (some 0) (some r) (some s) = s/r := by
    simp [cr,det,top,bot]
  unfold delta quad
  rw [a,b,t,t,t,hi,hi,div_one,div_one]
  ring

omit [CharZero F] in
theorem delta_fixed (c : F → ℚ) (hi : ∀ x, c x⁻¹ = -c x) (x : F) (z : x ≠ 0) (o : x ≠ 1) :
    fixed (delta (quad c)) x = 2*(c x+c (-x)) - c (x^2) := by
  have t : 1-x⁻¹ ≠ 0 := by simp [sub_ne_zero, o]
  have u : x⁻¹/x = (x^2)⁻¹ := by field_simp
  have v : (1-x)/(1-x⁻¹) = -x := by
    rw [div_eq_iff t]
    field_simp
    ring
  have w : x⁻¹*(1-x)/(x*(1-x⁻¹)) = (-x)⁻¹ := by
    rw [div_eq_iff (mul_ne_zero z t)]
    field_simp
    ring
  unfold fixed
  rw [five_terms c hi,u,v,w,hi,hi,hi]
  ring

theorem normalize_projective {t : Five F} (h : IsFive t) :
    ∃ c : F → ℚ, (∀ x, IsAlgebraic ℚ x → c x = 0) ∧ IsFour (quad c) ∧
      IsFive (t - delta (quad c)) ∧ (Closed t → Closed (t - delta (quad c))) ∧
      ∀ x, Transcendental ℚ x → fixed (t - delta (quad c)) x = 0 := by
  obtain ⟨c,off,hi,hs,eq⟩ := normalize h.symmetries
  have q := quad_ok c (off 0 isAlgebraic_zero) hi hs
  refine ⟨c,off,q,h.sub q.delta,fun k => k.adjust _,fun x hx => ?_⟩
  change fixed t x - fixed (delta (quad c)) x = 0
  rw [delta_fixed c hi x hx.ne_zero (fun e => hx (by rw [e]; exact isAlgebraic_one)),
    eq x hx,sub_self]

end BeilinsonSoule.Farey
