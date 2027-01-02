import PolarMultiply

/-!
At a first forbidden weight no product can have that weight in the
forbidden range. The statement also works at a first forbidden degree.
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

variable {i j w : ℕ}

def Earlier (F : Type) [Field F] (w : ℕ) :=
  ∀ i p, 0 < i → i < w → 2*i ≤ p → Vanishes F i p

def NoSplit (F : Type) [Field F] (d w : ℕ) :=
  ∀ p q i j, p+q=d → i+j=w → 0 < p → 0 < q → 0 < i → 0 < j →
    Vanishes F i p ∨ Vanishes F j q

theorem earlier_two (F : Type) [Field F] : Earlier F 2 := by
  intro i p hi hi' hp
  have he : i = 1 := by omega
  subst i
  exact weight_one_field F _ hp

theorem noSplit (h : Earlier F w) (hd : 2*w ≤ d) : NoSplit F d w := by
  intro p q i j h1 h2 hp hq hi hj
  by_cases hh : 2*i ≤ p
  · exact .inl (h i p hi (by omega) hh)
  exact .inr (h j q hj (by omega) (by omega))

theorem noSplit_degree (h : ∀ i p, 0 < i → 2*i ≤ p → p < d → Vanishes F i p)
    (hd : 2*w ≤ d) : NoSplit F d w := by
  intro p q i j h1 h2 hp hq hi hj
  by_cases hh : 2*i ≤ p
  · exact .inl (h i p hi hh (by omega))
  exact .inr (h j q hj (by omega) (by omega))

theorem vanish_on {x : K F p} (h : Vanishes F i p) (he : Integral.psi F p x = (2:ℚ)^i • x) :
    x = 0 := by
  have hh : x ∈ (Integral.object F p).motivic i := sub_eq_zero.mpr he
  rw [show (Integral.object F p).motivic i = ⊥ from h] at hh
  exact hh

theorem pick_product_zero (h : NoSplit F d w) (e : p+q=d) (hp : 0 < p) (hq : 0 < q)
    (x : K F p) (y : K F q) : pick F d w (product F e hp hq x y) = 0 := by
  obtain ⟨n,hx⟩ := adams_band x
  obtain ⟨m,hy⟩ := adams_band y
  let L := product F e hp hq
  suffices hh : band (Integral.psi F p) 1 n ≤ LinearMap.ker ((pick F d w).comp (L.flip y)) from hh hx
  refine band_le fun i hi _ u hu => ?_
  suffices hh : band (Integral.psi F q) 1 m ≤ LinearMap.ker ((pick F d w).comp (L u)) from hh hy
  refine band_le fun j hj _ v hv => ?_
  show pick F d w (product F e hp hq u v) = 0
  by_cases he : i+j=w
  · rcases h p q i j e he hp hq hi hj with h1|h1
    · rw [vanish_on h1 hu,map_zero,LinearMap.zero_apply,map_zero]
    rw [vanish_on h1 hv,map_zero,map_zero]
  exact pick_kills (product_eigen e hp hq hu hv) he

theorem cross_zero (h : NoSplit F d w) (e : p+q=d) (hp : 0 < p) (hq : 0 < q)
    (x : Level F p n) (y : Level F q m) :
    detect w (kronGL F n m) (cross e x y) = 0 := by
  rw [← pick_product e hp hq,pick_product_zero h]

#print axioms earlier_two
#print axioms noSplit
#print axioms noSplit_degree
#print axioms vanish_on
#print axioms pick_product_zero
#print axioms cross_zero

end WeightProof.Polar
