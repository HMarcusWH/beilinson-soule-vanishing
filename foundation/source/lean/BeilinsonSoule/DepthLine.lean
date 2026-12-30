module

public import BeilinsonSoule.DepthPair

/-!
A split function of the line is any product or quotient of nonzero
constants and nonzero linear factors. Every pair of split functions
has zero symbol modulo the constant factors. Approximating both
entries on one such line gives the four-symbol bound.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Depth

variable {F W : Type*} [Field F] [AddCommGroup W]

inductive Line (K : Subfield F) (t : F) : F → Prop
  | scalar (a : F) (ha : a ∈ K) (h : a ≠ 0) : Line K t a
  | linear (a : F) (ha : a ∈ K) (h : t-a ≠ 0) : Line K t (t-a)
  | quotient {x y : F} (hx : Line K t x) (hy : Line K t y) : Line K t (x/y)

variable {K : Subfield F} {t : F}

theorem Line.nz {x : F} (h : Line K t x) : x ≠ 0 := by
  induction h with
  | scalar _ _ h => exact h
  | linear _ _ h => exact h
  | quotient _ _ h g => exact div_ne_zero h g

namespace Pairing

variable (B : Pairing F W) (constant : ∀ a ∈ K, ∀ b : F, a ≠ 0 → b ≠ 0 → B.ev a b = 0)

include constant in
theorem scale {x y a b : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (ma : a ∈ K) (mb : b ∈ K) (ha : a ≠ 0) (hb : b ≠ 0) :
    B.ev (x/a) (y/b) = B.ev x y := by
  rw [B.quotient hx ha (div_ne_zero hy hb),constant _ ma _ ha (div_ne_zero hy hb),
    sub_zero,B.skew _ _ hx (div_ne_zero hy hb),B.quotient hy hb hx,
    constant _ mb _ hb hx,sub_zero,← B.skew _ _ hx hy]

theorem self {x : F} (hx : x ≠ 0) [Module ℚ W] : B.ev x x = 0 := by
  have h : (2:ℚ) • B.ev x x = 0 := by
    rw [two_smul,add_eq_zero_iff_eq_neg]
    exact B.skew x x hx hx
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

variable [Module ℚ W]

include constant in
theorem lines {a b : F} (ma : a ∈ K) (mb : b ∈ K) (ha : t-a ≠ 0) (hb : t-b ≠ 0) :
    B.ev (t-a) (t-b) = 0 := by
  by_cases eq : a = b
  · subst b
    exact B.self ha
  have u := sub_ne_zero.mpr (Ne.symm eq)
  have v := sub_ne_zero.mpr eq
  have e : 1 - (t-a)/(b-a) = (t-b)/(a-b) := by
    rw [show a-b = -(b-a) from (neg_sub _ _).symm, div_neg]
    field_simp
    ring
  have h := B.rel _ (div_ne_zero ha u) (by rw [e];exact div_ne_zero hb v)
  rw [e,B.scale constant ha hb (K.sub_mem mb ma) (K.sub_mem ma mb) u v] at h
  exact h

include constant in
theorem line_left {x b : F} (hx : Line K t x) (mb : b ∈ K) (hb : t-b ≠ 0) :
    B.ev x (t-b) = 0 := by
  induction hx with
  | scalar a ma ha => exact constant _ ma _ ha hb
  | linear a ma ha => exact B.lines constant ma mb ha hb
  | quotient hx hy p q => rw [B.quotient hx.nz hy.nz hb,p,q,sub_zero]

include constant in
theorem line {x y : F} (hx : Line K t x) (hy : Line K t y) : B.ev x y = 0 := by
  induction hx with
  | scalar a ma ha => exact constant _ ma _ ha hy.nz
  | linear a ma ha => rw [B.skew _ _ ha hy.nz,B.line_left constant hy ma ha,neg_zero]
  | quotient hx hz p q => rw [B.quotient hx.nz hz.nz hy.nz,p,q,sub_zero]

variable (D : Group F)

def Four (z : W) := ∃ u v, B.Two D u ∧ B.Two D v ∧ z = u - v

def suitable (w f : F) := D.ok (1+w) ∧ ∃ g, admissible D w g ∧ admissible D w (f*g)

omit [Module ℚ W] in
theorem reduce_two {a f : F} (hf : f ≠ 0) (ok : suitable D (a-1) f) :
    B.Two D (B.ev a f) := by
  obtain ⟨hu,g,hg,hf'⟩ := ok
  have h := B.two D hf hu hg hf'
  rwa [add_sub_cancel] at h

include constant in
theorem four {x y u v : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : Line K t u) (hv : Line K t v)
    (xu : suitable D (x/u - 1) y) (yv : suitable D (y/v - 1) u) :
    B.Four D (B.ev x y) := by
  refine ⟨_,_,B.reduce_two D hy xu,B.reduce_two D hu.nz yv,?_⟩
  rw [B.quotient hx hu.nz hy,B.quotient hy hv.nz hu.nz,
    B.line constant hv hu,sub_zero,B.skew u y hu.nz hy]
  abel

end Pairing
end BeilinsonSoule.Depth
