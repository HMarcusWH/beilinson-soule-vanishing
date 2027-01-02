import PolarLeibniz

/-!
From vanishing of every high quotient to an explicit finite spectral span.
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


variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : V →ₗ[ℚ] V}
    {w l i : ℕ}

theorem spectral_sum {x : V} (hx : x ∈ band T 1 n) :
    ∑ i ∈ Finset.Icc 1 n, isolate T i n x = x := by
  let L : V →ₗ[ℚ] V := ∑ i ∈ Finset.Icc 1 n, isolate T i n
  suffices hh : band T 1 n ≤ LinearMap.ker (L - LinearMap.id) by
    have he : L x - x = 0 := hh hx
    simpa only [L,LinearMap.sum_apply] using sub_eq_zero.mp he
  refine band_le fun i hi hin y hy => ?_
  show L y - y = 0
  unfold L
  rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_Icc.mpr ⟨hi,hin⟩),
    isolate_fixed hy,sub_self]
  exact fun _ _ h => isolate_kill hy hi hin h

theorem pick_isolate (w n : ℕ) (x : K F d) :
    pick F d w (isolate (Integral.psi F d) w n x) = pick F d w x := by
  have he (y : K F d) : scale F d w (pick F d w y) = pick F d w (Integral.psi F d y) :=
    (pick_psi w y).symm
  rw [← isolate_map _ he]
  exact isolate_fixed rfl n

theorem pick_band {x : K F d} (hx : x ∈ band (Integral.psi F d) 1 n) (hw : n < w) :
    pick F d w x = 0 := by
  suffices hh : band (Integral.psi F d) 1 n ≤ LinearMap.ker (pick F d w) from hh hx
  exact band_le (fun _ _ hi _ he => pick_kills he (by omega))

theorem band_of_pick {x : K F d} (h : ∀ w, n < w → pick F d w x = 0) :
    x ∈ band (Integral.psi F d) 1 n := by
  obtain ⟨m,hm⟩ := adams_band x
  rw [← spectral_sum hm]
  refine (band _ _ _).sum_mem fun i hi => ?_
  by_cases hn : i ≤ n
  · exact band_mem (Finset.mem_Icc.mp hi).1 hn (isolate_image hm i)
  have he : isolate (Integral.psi F d) i m x = 0 :=
    pick_detects (isolate_image hm i) (by rw [pick_isolate,h _ (by omega)])
  rw [he]
  exact (band _ _ _).zero_mem

theorem pick_iff {x : K F d} (hx : x ∈ band (Integral.psi F d) 1 n) :
    pick F d w x = 0 ↔ isolate (Integral.psi F d) w n x = 0 := by
  rw [← pick_isolate w n]
  exact ⟨pick_detects (isolate_image hx w),fun h => by rw [h,map_zero]⟩

#print axioms spectral_sum
#print axioms pick_isolate
#print axioms pick_band
#print axioms band_of_pick
#print axioms pick_iff

end WeightProof.Polar
