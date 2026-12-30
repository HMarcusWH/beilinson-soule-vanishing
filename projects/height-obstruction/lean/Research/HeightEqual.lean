module

public import Research.HeightLine
public import Research.HeightArc

/-!
The common-height obstruction on the actual field of rational functions.
The parameter is zero at the chosen endpoint. The involution need only
invert the first two arguments.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open WithZero Polynomial

namespace BeilinsonSoule.Height

variable {K : Type*} [Field K] [CharZero K]
variable {D : Frame (RatFunc K)} {x y t z : RatFunc K}

theorem Adapted.jac_zero (a : Adapted D)
    (hx : x ≠ 0) (hy : y ≠ 0) (ht0 : t ≠ 0) (hz : z ≠ 0)
    (he : ht x y = ht t z) : jac D x y t = 0 := by
  by_cases hs : grad z t = 0
  · by_cases hr : grad t z = 0
    · have h : g t = 0 := by
        rw [eliminate _ _ ht0 hz,hr,hs]
        ring
      have e : logcol D t = fun _ => 0 := by
        funext i
        unfold logcol dl
        rw [critical_constant _ h (by exact OfNat.ofNat_ne_zero _),zero_div]
      rw [jac,e]
      simp [det]
    · have he' : ht x y = ht z t := he.trans (by unfold ht; ring)
      have m := make_minors D hx hy hz ht0 he' hr
      have zero := a.global_zero m hx hy hz ht0 hr
      have e := m.abd
      rw [zero,mul_zero] at e
      exact e
  have m := make_minors D hx hy ht0 hz he hs
  have zero := a.global_zero m hx hy ht0 hz hs
  rw [m.abc,zero,mul_zero]

noncomputable abbrev origin (K : Type*) [Field K] : Valuation (RatFunc K) ℤᵐ⁰ :=
  atPrime (Polynomial.idealX K)

theorem Adapted.at_zero (a : Adapted D) :
    Chart (origin K) D RatFunc.X :=
  a.prime _ Polynomial.X Polynomial.X_ne_zero (Polynomial.idealX_span K)

theorem Adapted.no_generic (a : Adapted D) (σ : RatFunc K →+* RatFunc K)
    {u w : K} (hu : u ≠ 0) (hc : 1-u ≠ 0) (hw : w ≠ 0)
    (a1 : D 1 (RatFunc.C u) = 1) (a2 : D 2 (RatFunc.C u) = 0)
    (b1 : D 1 (RatFunc.C w) = 0) (b2 : D 2 (RatFunc.C w) = 1)
    (hx : origin K (x - RatFunc.C u) < 1)
    (hy : origin K (y - RatFunc.C (1-u)) < 1)
    (hw' : origin K (t - RatFunc.C w) < 1)
    (hz : z ≠ 0)
    (hσx : σ x = x⁻¹) (hσy : σ y = y⁻¹) : ht x y ≠ ht t z := by
  intro he
  have uu := prime_constant (Polynomial.idealX K) hu
  have cc := prime_constant (Polynomial.idealX K) hc
  have ww := prime_constant (Polynomial.idealX K) hw
  rw [map_sub RatFunc.C,map_one RatFunc.C] at cc hy
  have hord (n : ℤ) (hn : 0 < n) : origin K (n:RatFunc K) = 1 := by
    have r := prime_constant (Polynomial.idealX K)
      (show (n : K) ≠ 0 by exact_mod_cast hn.ne')
    rw [map_intCast] at r
    exact r
  have nz {r : RatFunc K} (hr : origin K r = 1) : r ≠ 0 :=
    (origin K).pos_iff.mp (by rw [hr];exact zero_lt_one)
  have zero := a.jac_zero (nz (unit_close hx uu)) (nz (unit_close hy cc))
    (nz (unit_close hw' ww)) hz he
  exact a.at_zero.forbid σ hord uu cc ww hx hy hw' a.dx
    (a.tangentX 1 (by decide)) (a.tangentX 2 (by decide)) a1 a2 b1 b2 hσx hσy zero

end BeilinsonSoule.Height
