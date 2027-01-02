import TorusWeight
import TorusImage

/-! Any nonmatching Adams eigenvalue excludes the entire stable
diagonal image, for sums as well as individual cycle images. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open PolyRep Stable SixPoint.Elimination
open WeightProof
open scoped Classical

namespace WeightProof.Torus

open StablePencil WitnessTransfer Stages

variable {F : Type} [Field F] {w d r n m : ℕ} {u : r ≤ n} {v : wedgeRank r ≤ n}
    {z : Chain (SquareGL F r)} {a : Chain (SquareGL F r × SquareGL F r)}
    {b : Chain (SquareGL F n)}

theorem toral_adams (hd : 0 < d) (hp : z ∈ Primitive _ d) (hz : z ∈ toral F d r) :
    Integral.psi F d (ι r (pcl d ⟨z,hp⟩)) = (2 : ℚ)^d • ι r (pcl d ⟨z,hp⟩) := by
  obtain ⟨s,h,he⟩ := hz
  obtain ⟨a,ha⟩ := (atStage_iff (push_cycle _ hp.1)).mp he
  have hc := torus_adams hd (axis F s).subtype (fun g => g.property) a
    (pfwd d (SquareGL.pad F h) (pcl d ⟨z,hp⟩)) ha
  rwa [compat] at hc

theorem atRank_adams (ht : AtRank d u v w z a b) :
    Integral.psi F d (ι r (pcl d ⟨z,primitive ht⟩)) =
      (2 : ℚ)^(w+1) • ι r (pcl d ⟨z,primitive ht⟩) := by
  let x : Primitive (SquareGL F r) d := ⟨z,primitive ht⟩
  have hb : (ExteriorWitness.defect u v w x).val ∈ Boundary _ d := by
    change push (SquareGL.pad F v) (push ((wedge r).gl F) z) -
      ((r : ℚ) - 2^w) • push (SquareGL.pad F u) z ∈ _
    refine ⟨b,ht.2.2.1,?_⟩
    rw [ht.2.2.2.2.2,push_push,Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
  exact (ExteriorWitness.stable_defect u v w x).mp (by
    rw [(pcl_zero _ _).mpr hb,map_zero])

theorem toral_fill (hd : 0 < d) (hne : w+1 ≠ d) (ht : AtRank d u v w z a b)
    (hz : z ∈ toral F d r) : z ∈ stableKernel F d r := by
  apply (mem_kernel (primitive ht)).mpr
  exact disjoint (toral_adams hd (primitive ht) hz) (atRank_adams ht) hne

theorem padding_fill (hd : 2*(w+1) ≤ d) (ht : AtRank d u v w z a b)
    (hz : z ∈ toral F d r) :
    ∃ (s : ℕ) (p : r ≤ s), push (SquareGL.pad F p) z ∈ Boundary _ d :=
  (kernel_iff (primitive ht)).mp (toral_fill (by omega) (by omega) ht hz)

#print axioms toral_adams
#print axioms atRank_adams
#print axioms toral_fill
#print axioms padding_fill

end WeightProof.Torus
