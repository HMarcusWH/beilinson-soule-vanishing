import PolarBands
import PolarLaws

/-! Block doubling is semisimple in every positive degree and the
eigenvalue two cuts out precisely the stable primitives. -/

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

variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : V →ₗ[ℚ] V}

theorem band_inverse {x : V} (hx : x ∈ band T 2 d) :
    ∃ y ∈ band T 2 d, T y - (2 : ℚ) • y = x := by
  let L : V →ₗ[ℚ] V := T - (2 : ℚ) • LinearMap.id
  suffices hh : band T 2 d ≤ (band T 2 d).map L from hh hx
  refine band_le fun i hi hin x he => ?_
  have hn : (2 : ℚ)^i - 2 ≠ 0 := by
    simpa only [pow_one] using power_ne (i := i) (j := 1) (by omega)
  refine ⟨((2 : ℚ)^i - 2)⁻¹ • x,(band T 2 d).smul_mem _ (band_mem hi hin he),?_⟩
  rw [map_smul]
  change ((2 : ℚ)^i - 2)⁻¹ • (T x - (2 : ℚ) • x) = x
  rw [he,← sub_smul,inv_smul_smul₀ hn]

theorem band_lift (hd : 0 < d) {x : V} (hx : T x - (2 : ℚ) • x ∈ band T 2 d) :
    x ∈ band T 1 d := by
  obtain ⟨y,hy,he⟩ := band_inverse hx
  have hh : T (x-y) = (2 : ℚ)^1 • (x-y) := by
    rw [map_sub,pow_one,smul_sub]
    rw [show T y = T x - (2 : ℚ) • x + (2 : ℚ) • y from sub_eq_iff_eq_add.mp he]
    abel
  have hw := (band T 1 d).add_mem (band_mem le_rfl hd hh) (band_mono (by decide) le_rfl hy)
  rwa [sub_add_cancel] at hw

theorem spectrum (F : Type) [Field F] (hd : 0 < d) :
    ∀ x : Space F d, x ∈ band (double F d) 1 d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x
    apply band_lift hd
    rw [← merge_reduced]
    refine band_map (merge F d) double_merge ?_
    apply reduced_into hd
    intro p q e hp hq a b
    subst d
    exact band_mul (l := 1) (k := 1) (p := p) (q := q) (T := double F p)
      (S := double F q) (R := bothDouble F (p+q)) (both F (rfl : p+q=p+q))
      (double_cross (F := F) (p := p) (q := q) rfl)
      (ih p (by omega) hp a) (ih q (by omega) hq b)

theorem both_band (e : p+q=d) (hp : 0 < p) (hq : 0 < q)
    (x : Space F p) (y : Space F q) :
    both F e x y ∈ band (bothDouble F d) 2 d := by
  subst d
  exact band_mul (l := 1) (k := 1) (p := p) (q := q) (T := double F p)
      (S := double F q) (R := bothDouble F (p+q)) (both F (rfl : p+q=p+q))
      (double_cross (F := F) (p := p) (q := q) rfl) (spectrum F hp x) (spectrum F hq y)

theorem reduced_band (hd : 0 < d) (x : Space F d) :
    reduced F d x ∈ band (bothDouble F d) 2 d :=
  reduced_into hd _ (fun _ _ => both_band) x

def first (F : Type) [Field F] (d : ℕ) : Space F d →ₗ[ℚ] Space F d :=
  isolate (double F d) 1 d

theorem first_primitive (x : K F d) : first F d (includePrim F d x) = includePrim F d x :=
  isolate_fixed (by rw [pow_one,double_primitive]) d

theorem first_zero {x : Space F d} (hx : x ∈ band (double F d) 2 d) :
    first F d x = 0 := isolate_band (by decide) hx

theorem first_reduced (hd : 0 < d) (x : Space F d) :
    reduced F d (first F d x) = 0 := by
  rw [first,← isolate_map _ double_reduced]
  exact isolate_band (by decide) (reduced_band hd x)

theorem primitive_eigen (hd : 0 < d) (x : Space F d) :
    double F d x = (2 : ℚ) • x ↔ ∃ z, includePrim F d z = x := by
  refine ⟨fun h => ?_,by rintro ⟨z,rfl⟩;exact double_primitive z⟩
  apply (reduced_iff x).mp
  have hw := first_reduced hd x
  rwa [first,isolate_fixed (by rw [pow_one,h])] at hw

#print axioms band_inverse
#print axioms band_lift
#print axioms spectrum
#print axioms both_band
#print axioms reduced_band
#print axioms first_primitive
#print axioms first_zero
#print axioms first_reduced
#print axioms primitive_eigen

end WeightProof.Polar
