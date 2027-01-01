import StablePencil
import WitnessTransfer
import WeightProof.Specialization

/-!
The degree, representing rank, exterior witness rank and final filling
rank are independent. Keeping the last two ranks variable avoids a
homology stability assumption. Cofinal input ranks suffice, even if the
witness rank is learned only after choosing the representative.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open Stable PolyRep SixPoint.Elimination
open scoped Classical

namespace WeightProof.Stages

open StablePencil WitnessTransfer

variable {F : Type} [Field F] {w d r n : ℕ} {u : r ≤ n} {v : wedgeRank r ≤ n}
    {z : Chain (SquareGL F r)} {a : Chain (SquareGL F r × SquareGL F r)}
    {b : Chain (SquareGL F n)}

def Large (w d r : ℕ) : Prop := 7 ≤ r ∧ d ≤ r ∧ 2^w + 2 ≤ r

/-- Stable boundaries in the primitive submodule can be tested using
one ordinary boundary after an unspecified finite padding. -/
theorem kernel_iff (hz : z ∈ Primitive _ d) :
    z ∈ stableKernel F d r ↔
      ∃ (s : ℕ) (h : r ≤ s), push (SquareGL.pad F h) z ∈ Boundary _ d := by
  rw [mem_kernel hz, Stable.ker]
  simp only [pfwd_pcl, pcl_zero]
  rfl

theorem primitive (h : AtRank d u v w z a b) : z ∈ Primitive _ d :=
  ⟨⟨h.1, h.2.2.2.1⟩, a, h.2.1, h.2.2.2.2.1⟩

private theorem eq_defect (u : r ≤ n) (v : wedgeRank r ≤ n)
    (w : ℕ) (x : Primitive (SquareGL F r) d) :
    (ExteriorWitness.defect u v w x).val =
      push (liftWedge F v) x.val - (((r : ℤ) - 2^w : ℤ) : ℚ) • push (SquareGL.pad F u) x.val := by
  change push (SquareGL.pad F v) (push ((wedge r).gl F) x.val) -
    ((r : ℚ) - 2^w) • push (SquareGL.pad F u) x.val = _
  rw [push_push, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]

/-- The extra rank in the exterior witness absorbs all padding of the defect. -/
theorem of_eigen (w : ℕ) (x : Primitive (SquareGL F r) d)
    (he : Integral.psi F d (ι r (pcl d x)) = (2 : ℚ) ^ (w+1) • ι r (pcl d x)) :
    ∃ (n : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n), ∃ a b, AtRank d u v w x.val a b := by
  let i := le_max_left r (wedgeRank r)
  let j := le_max_right r (wedgeRank r)
  have he' := (ExteriorWitness.stable_defect i j w x).mpr he
  obtain ⟨n,h,hn⟩ := (Stable.ker _).mp he'
  rw [pfwd_pcl, pcl_zero] at hn
  obtain ⟨a,ha,ea⟩ := x.property.2
  obtain ⟨b,hb,eb⟩ := hn
  refine ⟨n,i.trans h,j.trans h,a,b,x.property.1.1,ha,hb,x.property.1.2,ea,?_⟩
  change bd b = push (SquareGL.pad F h) (ExteriorWitness.defect i j w x).val at eb
  rw [eq_defect, map_sub, map_smul, push_push, push_push, SquareGL.pad_comp_pad] at eb
  have eq : (SquareGL.pad F h).comp (liftWedge F j) = liftWedge F (j.trans h) := by
    rw [liftWedge, ← MonoidHom.comp_assoc, SquareGL.pad_comp_pad]
  rw [eq] at eb
  exact eb

def Clears (F : Type) [Field F] (w d r : ℕ) : Prop :=
  ∀ (n : ℕ) (u : r ≤ n) (v : wedgeRank r ≤ n) z a b,
    AtRank d u v w z a b → z ∈ stableKernel F d r

theorem clears (h : Vanishes F (w+1) d) (r : ℕ) : Clears F w d r := by
  intro n u v z a b ht
  let x : Primitive (SquareGL F r) d := ⟨z, primitive ht⟩
  have hb : (ExteriorWitness.defect u v w x).val ∈ Boundary _ d := by
    rw [eq_defect]
    exact ⟨b,ht.2.2.1,ht.2.2.2.2.2⟩
  have he := (ExteriorWitness.stable_defect u v w x).mp (by
    rw [(pcl_zero _ _).mpr hb, map_zero])
  exact (mem_kernel (primitive ht)).mpr
    ((Submodule.eq_bot_iff _).mp h (ι r (pcl d x)) (sub_eq_zero.mpr he))

/-- The ranks to be checked may have an arbitrary prescribed lower bound. -/
theorem of_cofinal (h : ∀ M : ℕ, ∃ r ≥ M, Clears F w d r) : Vanishes F (w+1) d := by
  apply (Submodule.eq_bot_iff _).mpr
  change ∀ ⦃x : K F d⦄, Integral.psi F d x - (2 : ℚ) ^ (w+1) • x = 0 → x = 0
  intro x hx
  obtain ⟨k, _, y, hy⟩ := Stable.cover 0 x
  obtain ⟨r, hr, hclear⟩ := h k
  obtain ⟨z,hz⟩ := pcl_surj d (pfwd d (SquareGL.pad F hr) y)
  have hrep : ι r (pcl d z) = x := by rw [hz, compat, hy]
  obtain ⟨n,u,v,a,b,ht⟩ := of_eigen w z (by rw [hrep]; exact sub_eq_zero.mp hx)
  rw [← hrep]
  exact (mem_kernel z.property).mp (hclear n u v z.val a b ht)

theorem vanishes_iff :
    Vanishes F (w+1) d ↔ ∀ r, Large w d r → Clears F w d r := by
  refine ⟨fun h r _ => clears h r, fun h => of_cofinal fun M => ?_⟩
  have hpow : 0 ≤ (2:ℕ)^w := Nat.zero_le _
  exact ⟨M + 7 + d + 2^w, by omega, h _ (by unfold Large; omega)⟩

/-- All degrees in the stable primitive conjecture, including odd degrees.
The matrix coefficient is always at least two. -/
theorem all_iff :
    BeilinsonSoule ↔
      ∀ (k : Type) [Field k], Bounded.Generated k →
        ∀ w d r, 0 < w → 2*(w+1) ≤ d → Large w d r →
          Clears (AlgebraicClosure k) w d r := by
  refine ⟨fun h k _ _ w d r _ hd _ => clears (h _ _ _ (by omega) hd) r, ?_⟩
  intro h
  apply weights_ge_two_iff.mpr
  intro F inst q d hq hd
  cases q with
  | zero => omega
  | succ w =>
    exact (Specialization.closure_iff _ _).mpr
      (fun k _ hk => vanishes_iff.mpr (fun r hr => h k hk w d r (by omega) hd hr)) F

#print axioms kernel_iff
#print axioms primitive
#print axioms of_eigen
#print axioms clears
#print axioms of_cofinal
#print axioms vanishes_iff
#print axioms all_iff

end WeightProof.Stages
