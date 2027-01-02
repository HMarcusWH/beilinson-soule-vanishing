import PolarFinite
import PolarLambda

/-!
A degree d class on GL(n) has primitive projection with Adams weights
at most n*d. The bound also holds after any single exterior power.
There is no vanishing or homological stability hypothesis.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


open Grid

variable {w i j : ℕ}

theorem mixed_leib (hd : 0 < d) (f : G →* Single F n) (g : G →* Single F m)
    (h : ∀ p q (e : p+q=d) (hp : 0 < p) (hq : 0 < q) (u : Hom G p) (v : Hom G q),
      pick F d w (product F e hp hq (symbol f u) (symbol g v)) = 0)
    (x : Hom G d) :
    detect w (tens f g) x = (n:ℚ) • detect w g x + (m:ℚ) • detect w f x := by
  let L := detect (d := d) w (tens (f.comp (MonoidHom.fst G G)) (g.comp (MonoidHom.snd G G)))
  have hh : ∀ p q (e : p+q=d), 0 < p → 0 < q →
      ∀ (u : Hom G p) (v : Hom G q), cross e u v ∈ LinearMap.ker L := by
    intro p q e hp hq u v
    have ht := h p q e hp hq u v
    rw [product_symbol] at ht
    exact ht
  have ht := mixed_span (MonoidHom.id G) (MonoidHom.id G) hd (LinearMap.ker L) hh x
  rw [LinearMap.mem_ker,map_sub,map_sub] at ht
  simp only [L,detect_comp] at ht
  have e1 : (tens (f.comp (MonoidHom.fst G G)) (g.comp (MonoidHom.snd G G))).comp
      ((MonoidHom.id G).prod (1 : G →* G)) = tens f (1 : G →* Single F m) := by
    refine MonoidHom.ext fun a => ?_
    change kronGL F n m (f a,g 1) = kronGL F n m (f a,1)
    rw [map_one]
  have e2 : (tens (f.comp (MonoidHom.fst G G)) (g.comp (MonoidHom.snd G G))).comp
      ((1 : G →* G).prod (MonoidHom.id G)) = tens (1 : G →* Single F n) g := by
    refine MonoidHom.ext fun a => ?_
    change kronGL F n m (f 1,g a) = kronGL F n m (1,g a)
    rw [map_one]
  rw [e1,e2] at ht
  change detect w (tens f g) x - pick F d w (bil x f (1 : G →* Single F m)) -
    pick F d w (bil x (1 : G →* Single F n) g) = 0 at ht
  rw [bil_symm x 1,bil_trivial hd,bil_trivial hd,map_smul,map_smul] at ht
  rw [← sub_eq_zero,add_comm,← sub_sub]
  exact ht

def BoundedExterior (F : Type) [Field F] (n d : ℕ) :=
  ∀ i (x : Level F d n), symbol ((lambda n i).gl F) x ∈ band (Integral.psi F d) 1 (n*d)

theorem exterior_rule_high (hd : 0 < d)
    (ih : ∀ p, p < d → 0 < p → BoundedExterior F n p)
    (hw : n*d < w) {x : Level F d n} {E : Fun n →ₗ[ℚ] K F d} (h : Evaluates x E) :
    ExteriorRule ((pick F d w).comp E) := by
  intro i j
  simp only [coeff_lambda,LinearMap.comp_apply,char_one,evaluator_mul h,h _]
  refine mixed_leib hd ((lambda n i).gl F) ((lambda n j).gl F) ?_ x
  intro p q e hp hq u v
  have hb := band_mul (product F e hp hq) (product_psi e hp hq)
    (ih p (by omega) hp i u) (ih q (by omega) hq j v)
  rw [← Nat.mul_add,e] at hb
  exact pick_band (band_mono (by decide : 1 ≤ 1+1) le_rfl hb) hw

theorem exterior_bound (F : Type) [Field F] (n : ℕ) (hd : 0 < d) : BoundedExterior F n d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i x
    obtain ⟨E,h⟩ := evaluator hd x
    apply band_of_pick
    intro w hw
    have h1 := exterior_rule_high hd ih hw h
    have h2 (j) : ((pick F d w).comp E) (sq n (PolyRep.coeff n j)) =
        (2:ℚ)^w • ((pick F d w).comp E) (PolyRep.coeff n j) := by
      rw [coeff_lambda,LinearMap.comp_apply,LinearMap.comp_apply,evaluator_psi hd h,pick_psi]
    have hn : n < w := (Nat.le_mul_of_pos_right n hd).trans_lt hw
    have hl := lambda_kill _ h1 h2 hn i
    rwa [LinearMap.comp_apply,coeff_lambda,h _] at hl

theorem symbol_bound (hd : 0 < d) (f : G →* Single F n) (x : Hom G d) :
    symbol f x ∈ band (Integral.psi F d) 1 (n*d) := by
  obtain ⟨E,h⟩ := evaluator hd (fwd d f x)
  have he := exterior_bound F n hd 1 (fwd d f x)
  rwa [← h _,← coeff_lambda,PolyRep.coeff_one,h _,gl_std,symbol_comp,MonoidHom.id_comp] at he

theorem detect_exact (hd : 0 < d) (f : G →* Single F n) (x : Hom G d) :
    detect w f x = 0 ↔ isolate (Integral.psi F d) w (n*d) (symbol f x) = 0 :=
  pick_iff (symbol_bound hd f x)

#print axioms mixed_leib
#print axioms exterior_rule_high
#print axioms exterior_bound
#print axioms symbol_bound
#print axioms detect_exact

end WeightProof.Polar
