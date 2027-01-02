import FramePrimitive
import Stages

/-!
Fix both ranks in advance. Above the degree the output is a genuine
boundary in the input group, without any further stabilization.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Matrix Module WeightProof.Polar

variable {F : Type} [Field F] {m : ℕ}

open PolyRep Stable SixPoint.Elimination
open WeightProof.StablePencil WeightProof.WitnessTransfer

variable {w r : ℕ} {u : r ≤ n} {v : wedgeRank r ≤ n}

theorem primitive_inj [Infinite F] (hd : 0 < d) (hn : d < n) :
    Function.Injective (ι n : Stage F d n →ₗ[ℚ] K F d) := by
  intro x y he
  apply Subtype.ext
  apply stable_inj hd hn
  rw [← prim_apply,← prim_apply,he]

theorem primitive_bij [Infinite F] (hd : 0 < d) (hn : d < n) :
    Function.Bijective (ι n : Stage F d n →ₗ[ℚ] K F d) :=
  ⟨primitive_inj hd hn,primitive_surj hd hn.le⟩

theorem primitive_boundary [Infinite F] (hd : 0 < d) (hr : d < r)
    {z : Chain (Single F r)} (hz : z ∈ Primitive _ d) :
    z ∈ stableKernel F d r ↔ z ∈ Boundary _ d := by
  rw [mem_kernel hz,map_eq_zero_iff _ (primitive_inj hd hr),pcl_zero]

theorem fixed_witness [Infinite F] (hd : 0 < d) (hn : d < n)
    (u : r ≤ n) (v : wedgeRank r ≤ n) (w : ℕ) (z : Primitive (Single F r) d)
    (he : Integral.psi F d (ι r (pcl d z)) = (2:ℚ)^(w+1) • ι r (pcl d z)) :
    ∃ a b, AtRank d u v w z.val a b := by
  have hh := (ExteriorWitness.stable_defect u v w z).mpr he
  rw [map_eq_zero_iff _ (primitive_inj hd hn),pcl_zero] at hh
  obtain ⟨a,ha,ea⟩ := z.property.2
  obtain ⟨b,hb,eb⟩ := hh
  refine ⟨a,b,z.property.1.1,ha,hb,z.property.1.2,ea,?_⟩
  rw [eb]
  change push (SquareGL.pad F v) (push ((wedge r).gl F) z.val) -
    ((r : ℚ) - 2^w) • push (SquareGL.pad F u) z.val = _
  rw [push_push,Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]

theorem rank_test [Infinite F] (hd : 0 < d) (hr : d ≤ r) (hn : d < n)
    (u : r ≤ n) (v : wedgeRank r ≤ n) (w : ℕ) :
    Vanishes F (w+1) d ↔
      ∀ z a b, AtRank d u v w z a b → z ∈ stableKernel F d r := by
  constructor
  · intro h z a b ht
    exact Stages.clears h r n u v z a b ht
  intro h
  apply (Submodule.eq_bot_iff _).mpr
  change ∀ ⦃x : K F d⦄, Integral.psi F d x - (2:ℚ)^(w+1) • x = 0 → x = 0
  intro x hx
  obtain ⟨y,rfl⟩ := primitive_surj hd hr x
  obtain ⟨z,rfl⟩ := pcl_surj d y
  obtain ⟨a,b,ht⟩ := fixed_witness hd hn u v w z (sub_eq_zero.mp hx)
  exact (mem_kernel z.property).mp (h z.val a b ht)

theorem closed_test [Infinite F] (hd : 0 < d) (hr : d < r)
    (u : r ≤ n) (v : wedgeRank r ≤ n) (w : ℕ) :
    Vanishes F (w+1) d ↔
      ∀ (z : Chain (Single F r)) a b, AtRank d u v w z a b → z ∈ Boundary _ d := by
  rw [rank_test hd hr.le (hr.trans_le u) u v]
  exact ⟨fun h z a b ht => (primitive_boundary hd hr (Stages.primitive ht)).mp (h z a b ht),
    fun h z a b ht => boundary_kernel (h z a b ht)⟩

#print axioms primitive_inj
#print axioms primitive_bij
#print axioms primitive_boundary
#print axioms fixed_witness
#print axioms rank_test
#print axioms closed_test

end WeightProof.Frame
