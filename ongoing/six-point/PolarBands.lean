import PolarSpace

/-! Eigenspaces in a finite interval. No finiteness of the ambient
vector space is needed. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {V W U : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup U] [Module ℚ U] {l k n i j p q : ℕ}
    {T : V →ₗ[ℚ] V} {S : W →ₗ[ℚ] W} {R : U →ₗ[ℚ] U} {x : V} {y : W}

def band (T : V →ₗ[ℚ] V) (l n : ℕ) : Submodule ℚ V :=
  Submodule.span ℚ {x | ∃ i, l ≤ i ∧ i ≤ n ∧ T x = (2:ℚ)^i • x}

theorem band_mem (hi : l ≤ i) (hin : i ≤ n) (hx : T x = (2:ℚ)^i • x) : x ∈ band T l n :=
  Submodule.subset_span ⟨i,hi,hin,hx⟩

theorem band_le {W : Submodule ℚ V}
    (h : ∀ i, l ≤ i → i ≤ n → ∀ x, T x = (2:ℚ)^i • x → x ∈ W) :
    band T l n ≤ W := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨i,hi,hin,he⟩
  exact h i hi hin x he

theorem band_mono (hl : k ≤ l) (hn : n ≤ j) : band T l n ≤ band T k j :=
  band_le fun _ hi hin _ hx => band_mem (hl.trans hi) (hin.trans hn) hx

theorem band_map (f : V →ₗ[ℚ] W) (h : ∀ x, S (f x) = f (T x)) (hx : x ∈ band T l n) :
    f x ∈ band S l n := by
  suffices hh : band T l n ≤ (band S l n).comap f from hh hx
  refine band_le fun i hi hin x he => band_mem hi hin ?_
  rw [h,he,map_smul]

theorem band_mul (f : V →ₗ[ℚ] W →ₗ[ℚ] U) (h : ∀ x y, R (f x y) = f (T x) (S y))
    (hx : x ∈ band T l p) (hy : y ∈ band S k q) :
    f x y ∈ band R (l+k) (p+q) := by
  suffices hh : band T l p ≤ (band R (l+k) (p+q)).comap (f.flip y) from hh hx
  refine band_le fun i hi hip x he => ?_
  suffices hh : band S k q ≤ (band R (l+k) (p+q)).comap (f x) from hh hy
  refine band_le fun j hj hjq y hf => ?_
  show f x y ∈ band R (l+k) (p+q)
  exact band_mem (Nat.add_le_add hi hj) (Nat.add_le_add hip hjq)
    (by rw [h,he,hf,map_smul f,LinearMap.smul_apply,map_smul,smul_smul,pow_add])

theorem power_ne (h : i ≠ j) : (2:ℚ)^i - (2:ℚ)^j ≠ 0 :=
  sub_ne_zero.mpr ((pow_right_strictMono₀ (show (1:ℚ) < 2 by decide)).injective.ne h)

/-- Project to the eigenvalue indexed by j in the range from 1 to n. -/
def isolate (T : V →ₗ[ℚ] V) (j : ℕ) : ℕ → V →ₗ[ℚ] V
  | 0 => LinearMap.id
  | n+1 => if j = n+1 then isolate T j n else
    ((2:ℚ)^j - 2^(n+1))⁻¹ • ((T - (2:ℚ)^(n+1) • LinearMap.id).comp (isolate T j n))

theorem isolate_map (f : V →ₗ[ℚ] W) (h : ∀ x, S (f x) = f (T x)) (j n : ℕ) (x : V) :
    isolate S j n (f x) = f (isolate T j n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [isolate,isolate]
    split
    · exact ih
    simp only [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.id_apply,ih,h,map_smul,map_sub]

theorem isolate_fixed (hx : T x = (2:ℚ)^j • x) (n : ℕ) : isolate T j n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [isolate]
    split
    · exact ih
    next h =>
      rw [LinearMap.smul_apply,LinearMap.comp_apply,ih,LinearMap.sub_apply,
        LinearMap.smul_apply,LinearMap.id_apply,hx,← sub_smul,inv_smul_smul₀ (power_ne h)]

theorem isolate_kill (hx : T x = (2:ℚ)^i • x) (hi : 0 < i)
    (hin : i ≤ n) (hne : j ≠ i) : isolate T j n x = 0 := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [isolate]
    split
    · exact ih hx (by omega)
    by_cases he : i ≤ n
    · simp [ih hx he]
    have h : i = n+1 := by omega
    rw [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.id_apply,← isolate_map T (fun _ => rfl),hx,h,map_smul,sub_self,smul_zero]

theorem isolate_band (hj : j < l) (hx : x ∈ band T l n) : isolate T j n x = 0 := by
  suffices hh : band T l n ≤ LinearMap.ker (isolate T j n) from hh hx
  exact band_le fun i hi hin _ he => isolate_kill he (by omega) hin (by omega)

theorem isolate_image (hx : x ∈ band T 1 n) (j : ℕ) :
    T (isolate T j n x) = (2:ℚ)^j • isolate T j n x := by
  suffices hh : band T 1 n ≤ LinearMap.ker
      ((T - (2:ℚ)^j • LinearMap.id).comp (isolate T j n)) from sub_eq_zero.mp (hh hx)
  refine band_le fun i hi hin x he => ?_
  show T (isolate T j n x) - (2:ℚ)^j • isolate T j n x = 0
  by_cases h : j = i
  · subst i
    rw [isolate_fixed he,he,sub_self]
  rw [isolate_kill he hi hin h,map_zero,smul_zero,sub_self]

theorem isolate_closed {W : Submodule ℚ V} (h : ∀ x ∈ W, T x ∈ W)
    (hx : x ∈ W) (j n : ℕ) : isolate T j n x ∈ W := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [isolate]
    split
    · exact ih
    exact W.smul_mem _ (W.sub_mem (h _ ih) (W.smul_mem _ ih))

#print axioms band_mem
#print axioms band_le
#print axioms band_mono
#print axioms band_map
#print axioms band_mul
#print axioms power_ne
#print axioms isolate_map
#print axioms isolate_fixed
#print axioms isolate_kill
#print axioms isolate_band
#print axioms isolate_image
#print axioms isolate_closed

end WeightProof.Polar
