import PolarAdams

/-!
Weight detection in arbitrary stable homology. We use the cokernel of
the Adams difference to keep linearity on images of components. The
restriction to the matching primitive eigenspace is injective.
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

theorem stage_band (x : Stage F d n) : ι n x ∈ band (Integral.psi F d) 1 n := by
  obtain ⟨E,h⟩ := Modular.over_field x
  have hh : Spectral.Law (Integral.psi F d) n (ι n x) := by
    rw [← Stable.test_std,← h]
    apply Spectral.tangent E h.leib
    intro m ρ
    rw [h,Stable.test,LinearMap.comp_apply,Integral.psi_ι,h.adams]
  exact hh.mem (fun i hi hin y hy => band_mem hi hin (sub_eq_zero.mp hy))

theorem adams_band (x : K F d) : ∃ n, x ∈ band (Integral.psi F d) 1 n := by
  obtain ⟨n,_,y,rfl⟩ := Stable.cover 0 x
  exact ⟨n,stage_band y⟩

def other (F : Type) [Field F] (d q : ℕ) :=
  LinearMap.range (Spectral.op (Integral.psi F d) q)

abbrev Weight (F : Type) [Field F] (d q : ℕ) := K F d ⧸ other F d q

def pick (F : Type) [Field F] (d q : ℕ) : K F d →ₗ[ℚ] Weight F d q :=
  (other F d q).mkQ

theorem pick_zero (x : K F d) : pick F d q x = 0 ↔
    ∃ y, Integral.psi F d y - (2 : ℚ)^q • y = x := Submodule.Quotient.mk_eq_zero _

theorem pick_psi (q : ℕ) (x : K F d) :
    pick F d q (Integral.psi F d x) = (2 : ℚ)^q • pick F d q x := by
  rw [← map_smul,← sub_eq_zero,← map_sub,pick_zero]
  exact ⟨x,rfl⟩

theorem pick_kills {x : K F d} (he : Integral.psi F d x = (2 : ℚ)^p • x)
    (hne : p ≠ q) : pick F d q x = 0 := by
  have h := pick_psi q x
  rw [he,map_smul,← sub_eq_zero,← sub_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (power_ne hne)

theorem pick_detects {x : K F d} (he : Integral.psi F d x = (2 : ℚ)^q • x)
    (hx : pick F d q x = 0) : x = 0 := by
  obtain ⟨y,rfl⟩ := (pick_zero x).mp hx
  obtain ⟨n,hn⟩ := adams_band y
  have hh := isolate_fixed he n
  rw [map_sub,map_smul,isolate_map (Integral.psi F d) (fun z => rfl : ∀ z, Integral.psi F d
    (Integral.psi F d z) = Integral.psi F d (Integral.psi F d z)),isolate_image hn q,sub_self] at hh
  exact hh.symm

def detect (q : ℕ) (f : G →* Single F n) : Hom G d →ₗ[ℚ] Weight F d q :=
  (pick F d q).comp (symbol f)

theorem detect_apply (q : ℕ) (f : G →* Single F n) (x : Hom G d) :
    detect q f x = pick F d q (symbol f x) := rfl

theorem detect_join (hd : 0 < d) (q : ℕ) (f : G →* Single F n)
    (g : G →* Single F m) (x : Hom G d) :
    detect q (join f g) x = detect q f x + detect q g x := by
  simp only [detect_apply,symbol_join hd,map_add]

theorem detect_perm {f : G →* Single F n} {g : G →* Single F m} (h : Permuted f g) :
    detect (d := d) q f = detect q g := by rw [detect,detect,symbol_perm h]

theorem detect_pad (u : n ≤ m) (f : G →* Single F n) :
    detect (d := d) q ((SquareGL.pad F u).comp f) = detect q f := by
  rw [detect,detect,symbol_pad]

theorem detect_comp (q : ℕ) (f : H →* Single F n) (g : G →* H) (x : Hom G d) :
    detect q f (fwd d g x) = detect q (f.comp g) x := by
  rw [detect_apply,symbol_comp,detect_apply]

#print axioms stage_band
#print axioms adams_band
#print axioms pick_zero
#print axioms pick_psi
#print axioms pick_kills
#print axioms pick_detects
#print axioms detect_apply
#print axioms detect_join
#print axioms detect_perm
#print axioms detect_pad
#print axioms detect_comp

end WeightProof.Polar
