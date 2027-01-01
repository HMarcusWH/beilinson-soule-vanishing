import TrilogCohomology
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.FractionRing

/-!
Application to rational points on the affine line.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace WeightProof.Trilog

/- Residue of a fraction through charts whose denominators do not vanish at the point. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {A : Type} [CommRing A] {f : A →+* F} {g : A →+* k} {x y : F} {s t : k}

def chart (f : A →+* F) (g : A →+* k) (x : F) (s : k) : Prop :=
  ∃ p q, f q ≠ 0 ∧ g q ≠ 0 ∧ f p = x*f q ∧ g p = s*g q

theorem regular_chart (f : A →+* F) (g : A →+* k) (a : A) : chart f g (f a) (g a) :=
  ⟨a,1,by rw [map_one];exact one_ne_zero,by rw [map_one];exact one_ne_zero,by rw [map_one,mul_one],by rw [map_one,mul_one]⟩

theorem unique_chart (hi : Function.Injective f) (h : chart f g x s) (h' : chart f g x t) :
    s = t := by
  obtain ⟨a,b,_,hb,hu,hv⟩ := h
  obtain ⟨c,d,_,hd,hw,hz⟩ := h'
  have he : a*d = c*b := hi (by rw [map_mul,map_mul,hu,hw];ring)
  have he' := congrArg g he
  rw [map_mul,map_mul,hv,hz] at he'
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  linear_combination he'

theorem add_chart (h : chart f g x s) (h' : chart f g y t) : chart f g (x+y) (s+t) := by
  obtain ⟨a,b,hb',hb,hu,hv⟩ := h
  obtain ⟨c,d,hd',hd,hw,hz⟩ := h'
  refine ⟨a*d+c*b,b*d,by rw [map_mul];exact mul_ne_zero hb' hd',
    by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,hu,hw]; ring
  · rw [map_add,map_mul,map_mul,map_mul,hv,hz]; ring

theorem mul_chart (h : chart f g x s) (h' : chart f g y t) : chart f g (x*y) (s*t) := by
  obtain ⟨a,b,hb',hb,hu,hv⟩ := h
  obtain ⟨c,d,hd',hd,hw,hz⟩ := h'
  refine ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero hb' hd',
    by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_mul,map_mul,hu,hw]; ring
  · rw [map_mul,map_mul,hv,hz]; ring

theorem neg_chart (h : chart f g x s) : chart f g (-x) (-s) := by
  obtain ⟨a,b,hb',hb,hu,hv⟩ := h
  exact ⟨-a,b,hb',hb,by rw [map_neg,hu,neg_mul],by rw [map_neg,hv,neg_mul]⟩

theorem inv_chart (hi : Function.Injective f) (h : chart f g x s) (hs : s ≠ 0) :
    chart f g x⁻¹ s⁻¹ := by
  obtain ⟨a,b,hb',hb,hu,hv⟩ := h
  have ha := show g a ≠ 0 from by rw [hv]; exact mul_ne_zero hs hb
  have ha' : f a ≠ 0 := by
    intro he
    have hh := hi (he.trans (map_zero f).symm)
    exact ha (hh ▸ map_zero g)
  have hx : x ≠ 0 := fun he => ha' (by rw [hu,he,zero_mul])
  exact ⟨b,a,ha',ha,by rw [hu,inv_mul_cancel_left₀ hx],by rw [hv,inv_mul_cancel_left₀ hs]⟩

end

/- Assemble the fraction charts into a place and recover their values. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {A : Type} [CommRing A] {f : A →+* F} {g : A →+* k} {x y : F} {s t : k}

def chartResidue (f : A →+* F) (g : A →+* k) (x : F) : k :=
  if h : ∃ t, chart f g x t then h.choose else 0

theorem chart_spec (h : ∃ t, chart f g x t) : chart f g x (chartResidue f g x) := by
  rw [chartResidue,dite_eq_left h]
  exact h.choose_spec

theorem eval_chart (hi : Function.Injective f) (h : chart f g x s) :
    (∃ t, chart f g x t) ∧ chartResidue f g x = s :=
  ⟨⟨s,h⟩,unique_chart hi (chart_spec ⟨s,h⟩) h⟩

def chartPlace (f : A →+* F) (g : A →+* k) (hi : Function.Injective f)
    (ht : ∀ x, (∃ s, chart f g x s) ∨ ∃ s, chart f g x⁻¹ s) : Place F k where
  ok x := ∃ s, chart f g x s
  r := chartResidue f g
  total := ht
  zero := eval_chart hi (by simpa only [map_zero] using regular_chart f g 0)
  one := eval_chart hi (by simpa only [map_one] using regular_chart f g 1)
  add hx hy := eval_chart hi (add_chart (chart_spec hx) (chart_spec hy))
  neg hx := eval_chart hi (neg_chart (chart_spec hx))
  mul hx hy := eval_chart hi (mul_chart (chart_spec hx) (chart_spec hy))
  inv hx hs := eval_chart hi (inv_chart hi (chart_spec hx) hs)

end

/- Over a Euclidean domain the coprime chart of a fraction or of its inverse is regular. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {A : Type} [EuclideanDomain A] [Algebra A F] [IsFractionRing A F]

theorem reduced_pair (a b : A) (hb : b ≠ 0) :
    ∃ c d : A, d ≠ 0 ∧ IsCoprime c d ∧ a*d = c*b := by
  let g := EuclideanDomain.gcd a b
  obtain ⟨c,hc⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨d,hd⟩ := EuclideanDomain.gcd_dvd_right a b
  change a = g*c at hc
  change b = g*d at hd
  have hn := mul_ne_zero_iff.mp (hd ▸ hb : g*d ≠ 0)
  refine ⟨c,d,hn.2,?_,by rw [hc,hd];ring⟩
  refine ⟨EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b,?_⟩
  apply mul_left_cancel₀ hn.1
  have ht : g = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b :=
    EuclideanDomain.gcd_eq_gcd_ab a b
  linear_combination -ht - EuclideanDomain.gcdA a b * hc - EuclideanDomain.gcdB a b * hd

theorem reduced_chart (x : F) (g : A →+* k) :
    (∃ s, chart (algebraMap A F) g x s) ∨ ∃ s, chart (algebraMap A F) g x⁻¹ s := by
  let f := algebraMap A F
  obtain ⟨a,b,hb,hx⟩ := IsFractionRing.div_surjective A x
  obtain ⟨c,d,hd,he,hu⟩ := reduced_pair a b (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have hd' : f d ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hd
  have hb' : f b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hm : f c = x*f d := by
    have hh := congrArg f hu
    rw [map_mul,map_mul] at hh
    rw [← hx]
    change f c = f a / f b * f d
    field_simp
    linear_combination -hh
  rcases (he.map g).ne_zero_or_ne_zero with hc | h
  · have hc' : f c ≠ 0 := by
      intro hn
      have hh := IsFractionRing.to_map_eq_zero_iff.mp hn
      exact hc (hh ▸ map_zero g)
    have hne : x ≠ 0 := fun hy => hc' (by rw [hm,hy,zero_mul])
    exact Or.inr ⟨g d / g c,d,c,hc',hc,by rw [hm,inv_mul_cancel_left₀ hne],
      (div_mul_cancel₀ _ hc).symm⟩
  · exact Or.inl ⟨g c / g d,c,d,hd',h,hm,(div_mul_cancel₀ _ h).symm⟩

def atPrime (F : Type) [Field F] [Algebra A F] [IsFractionRing A F] (g : A →+* k) : Place F k :=
  chartPlace _ _ (IsFractionRing.injective _ _) (fun x => reduced_chart x g)

end

/- Specialization at any rational point of the line, including zero. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

abbrev RatLine (k : Type) [Field k] := FractionRing (Polynomial k)

def constants (k : Type) [Field k] : k →+* RatLine k :=
  (algebraMap (Polynomial k) (RatLine k)).comp Polynomial.C

def evaluate (t : k) : Place (RatLine k) k := atPrime _ (Polynomial.evalRingHom t)

theorem at_polynomial (t : k) (p : Polynomial k) :
    At (evaluate t) (algebraMap (Polynomial k) (RatLine k) p) (p.eval t) :=
  eval_chart (IsFractionRing.injective _ _) (regular_chart _ (Polynomial.evalRingHom t) p)

theorem at_constant (t u : k) : At (evaluate t) (constants k u) u := by
  simpa only [constants,RingHom.comp_apply,Polynomial.eval_C] using at_polynomial t (Polynomial.C u)

theorem evaluation_split (t : k) :
    (onH1 (evaluate t)).comp (onH1 (embedding (constants k))) = LinearMap.id :=
  cohomology_split (at_constant t)

theorem evaluation_zero (k : Type) [Field k] :
    (onH1 (evaluate (0 : k))).comp (onH1 (embedding (constants k))) = LinearMap.id :=
  evaluation_split _

theorem homotopy_iff (t : k) :
    Function.Surjective (onH1 (embedding (constants k))) ↔
      Function.Injective (onH1 (evaluate t)) := by
  have he (x : H1 k) : onH1 (evaluate t) (onH1 (embedding (constants k)) x) = x :=
    LinearMap.congr_fun (evaluation_split t) x
  constructor
  · intro hs a b hab
    obtain ⟨x,rfl⟩ := hs a
    obtain ⟨y,rfl⟩ := hs b
    rw [he,he] at hab
    exact congrArg _ hab
  · intro hi x
    exact ⟨onH1 (evaluate t) x,hi (he _)⟩

end

#print axioms regular_chart
#print axioms unique_chart
#print axioms add_chart
#print axioms mul_chart
#print axioms neg_chart
#print axioms inv_chart
#print axioms chart_spec
#print axioms eval_chart
#print axioms reduced_pair
#print axioms reduced_chart
#print axioms at_polynomial
#print axioms at_constant
#print axioms evaluation_split
#print axioms evaluation_zero
#print axioms homotopy_iff

end WeightProof.Trilog
