import PoleRestrict

/-!
Choose finite coordinates extending a prescribed finite block, preserving its projection.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open PolyRep Stable
open Matrix WeightProof.Integral WeightProof.Polar

variable {m : ℕ}


variable {G B : Type} [Group G] [AddCommGroup B] [Module F B] {k d : ℕ}

open WeightProof.OneCycle

def firstPart (k : ℕ) (x : Fin (m+k) → F) : Fin m → F :=
  fun i => x (i.castAdd k)

def lastPart (m : ℕ) (x : Fin (m+k) → F) : Fin k → F :=
  fun i => x (i.natAdd m)

omit [Field F] in
theorem parts_ext {x y : Fin (m+k) → F}
    (hl : firstPart k x = firstPart k y) (hr : lastPart m x = lastPart m y) : x=y := by
  funext i
  cases i using Fin.addCases with
  | left i => exact congrFun hl i
  | right i => exact congrFun hr i

def united (s : Port F (Fin m → F) B) (v : (Fin k → F) →ₗ[F] B) :
    (Fin (m+k) → F) →ₗ[F] B where
  toFun x := s.enter (firstPart k x) + v (lastPart m x)
  map_add' x y := by
    change s.enter (firstPart k x + firstPart k y) + v (lastPart m x + lastPart m y) = _
    rw [map_add,map_add,add_add_add_comm]
  map_smul' c x := by
    change s.enter (c • firstPart k x) + v (c • lastPart m x) =
      c • (s.enter (firstPart k x) + v (lastPart m x))
    rw [map_smul,map_smul,smul_add]

variable {s : Port F (Fin m → F) B} {v : (Fin k → F) →ₗ[F] B}

theorem first_ret (hv : ∀ a, s.leave (v a) = 0) (x : Fin (m+k) → F) :
    s.leave (united s v x) = firstPart k x := by
  change s.leave (_ + _) = _
  rw [map_add,s.back,hv,add_zero]

theorem united_inj (hv : ∀ a, s.leave (v a) = 0) (hi : Function.Injective v) :
    Function.Injective (united s v) := by
  intro x y he
  have hh := congrArg s.leave he
  rw [first_ret hv,first_ret hv] at hh
  refine parts_ext hh (hi ?_)
  change s.enter (firstPart k x) + _ = s.enter (firstPart k y) + _ at he
  rw [hh] at he
  exact add_left_cancel he

theorem united_range (s : Port F (Fin m → F) B) (v : (Fin k → F) →ₗ[F] B)
    (a : Fin m → F) (b : Fin k → F) :
    s.enter a + v b ∈ (united s v).range := by
  refine ⟨Fin.append a b,?_⟩
  have ha : firstPart k (Fin.append a b) = a := funext (Fin.append_left _ _)
  have hb : lastPart m (Fin.append a b) = b := funext (Fin.append_right _ _)
  change s.enter _ + v _ = _
  rw [ha,hb]

theorem coordinates (s : Port F (Fin m → F) B) (V : Submodule F B)
    (hV : V.FG) (he : s.enter.range ≤ V) :
    ∃ (k : ℕ) (v : (Fin k → F) →ₗ[F] B) (t : Port F (Fin (m+k) → F) B),
      (∀ a, s.leave (v a) = 0) ∧ t.enter = united s v ∧ V ≤ t.enter.range := by
  let L := V ⊓ s.leave.ker
  have hL : L.FG := Submodule.FG.of_le hV inf_le_left
  have : Module.Finite F L := Module.Finite.iff_fg.mpr hL
  let k := Module.finrank F L
  let e : (Fin k → F) ≃ₗ[F] L := (Module.finBasis F L).equivFun.symm
  let v := L.subtype.comp e.toLinearMap
  have hv : ∀ a, s.leave (v a) = 0 := fun a => (e a).prop.2
  have hi : Function.Injective v := L.subtype_injective.comp e.injective
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective (united s v)
    (LinearMap.ker_eq_bot.mpr (united_inj hv hi))
  refine ⟨k,v,⟨united s v,p,fun x => LinearMap.congr_fun hp x⟩,hv,rfl,?_⟩
  intro x hx
  have hh : x - s.enter (s.leave x) ∈ L := by
    refine ⟨V.sub_mem hx (he ⟨_,rfl⟩),LinearMap.mem_ker.mpr ?_⟩
    rw [map_sub,s.back,sub_self]
  obtain ⟨b,hb⟩ := e.surjective ⟨_,hh⟩
  have hy : v b = x - s.enter (s.leave x) := congrArg Subtype.val hb
  have h := united_range s v (s.leave x) b
  rw [hy,add_sub_cancel] at h
  exact h

#print axioms parts_ext
#print axioms first_ret
#print axioms united_inj
#print axioms united_range
#print axioms coordinates

end WeightProof.Pole
