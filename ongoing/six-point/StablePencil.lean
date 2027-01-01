import Tensor
import PencilWitness
import RankDrop

/-!
# Scalar restrictions for a nonzero stable primitive class

The exterior square carries stably zero primitive classes to stably zero
classes. Padding reflects stable vanishing by direct-limit compatibility.
These properties give both the height bound and a restriction on the
number of singular parameters of a circuit. Rank and degree are independent.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open PolyRep Stable SixPoint.Elimination SixPoint.PencilWitness

namespace WeightProof.StablePencil

variable {F : Type} [Field F] {m d r s : ℕ} {c : ℤ}

def stableKernel (F : Type) [Field F] (d r : ℕ) :
    Submodule ℚ (Chain (SquareGL F r)) :=
  (LinearMap.ker ((ι r : Stage F d r →ₗ[ℚ] K F d) ∘ₗ pcl d)).map
    (Primitive (SquareGL F r) d).subtype

theorem mem_kernel {x : Chain (SquareGL F r)}
    (hx : x ∈ Primitive (SquareGL F r) d) :
    x ∈ stableKernel F d r ↔ ι r (pcl d (⟨x, hx⟩ : Primitive (SquareGL F r) d)) = 0 := by
  constructor
  · rintro ⟨y, hy, he⟩
    have e : y = ⟨x, hx⟩ := Subtype.ext he
    rw [← e]
    exact hy
  · exact fun h => ⟨⟨x, hx⟩, h, rfl⟩

theorem boundary_kernel : Boundary (SquareGL F r) d ≤ stableKernel F d r := by
  intro x hx
  have hp : x ∈ Primitive (SquareGL F r) d :=
    ⟨boundary_le hx, (Boundary ..).sub_mem
      ((Boundary ..).sub_mem (push_boundary _ hx) (push_boundary _ hx)) (push_boundary _ hx)⟩
  apply (mem_kernel hp).mpr
  rw [(pcl_zero d ⟨x, hp⟩).mpr hx, map_zero]

theorem pad_reflects (u : r ≤ s) (x : Chain (SquareGL F r))
    (hx : x ∈ Primitive (SquareGL F r) d)
    (h : push (SquareGL.pad F u) x ∈ stableKernel F d s) : x ∈ stableKernel F d r := by
  apply (mem_kernel hx).mpr
  rw [← compat u, pfwd_pcl]
  exact (mem_kernel (push_primitive _ hx)).mp h

/-- Apply the tensor-square identity to the zero stable class. It satisfies
the Adams eigenvalue equation at any weight, so weight one suffices here. -/
theorem wedge_preserves (x : Chain (SquareGL F r)) (hx : x ∈ stableKernel F d r) :
    push ((wedge r).gl F) x ∈ stableKernel F d (wedgeRank r) := by
  obtain ⟨y, hy, rfl⟩ := hx
  change ι r (pcl d y) = 0 at hy
  apply (mem_kernel (push_primitive _ y.prop)).mpr
  change test (wedge r) (pcl d y) = 0
  have e := (ExteriorWitness.eigen_iff 0 (pcl d y)).mp (by rw [hy, map_zero, smul_zero])
  rwa [hy, smul_zero] at e

variable {z : Chain (SquareGL F r)}
  {a : Chain (SquareGL F r × SquareGL F r)} {b : Chain (SquareGL F (wedgeRank r))}

/-- Large coefficients force a filling after padding over the original
field, without any hypothesis on the stabilization maps. -/
theorem padded (u : r ≤ wedgeRank r)
    (h : Witness d ((wedge r).gl F) (SquareGL.pad F u) c z a b)
    (hs : z.support.card + a.support.card + b.support.card ≤ m)
    (hc : cost m d < c.natAbs) :
    Certificates.FitsAfterPadding (operations F)
      (⟨z, ⟨h.1, h.2.2.2.1⟩, a, h.2.1, h.2.2.2.2.1⟩ : Primitive (SquareGL F r) d) := by
  have hz : z ∈ Primitive (SquareGL F r) d :=
    ⟨⟨h.1, h.2.2.2.1⟩, a, h.2.1, h.2.2.2.2.1⟩
  apply (Certificates.fits_iff (Integral.object F d) ⟨z, hz⟩).mpr
  exact (mem_kernel hz).mp (eliminate (stableKernel F d r) (stableKernel F d (wedgeRank r))
    boundary_kernel wedge_preserves (pad_reflects u) h hs hc)

/-- Injectivity at the input rank alone brings this filling back to rank
`r`. No stability assumption is needed at the exterior rank. -/
theorem fixed (u : r ≤ wedgeRank r)
    (hinj : Function.Injective (ι r : Stage F d r →ₗ[ℚ] K F d))
    (h : Witness d ((wedge r).gl F) (SquareGL.pad F u) c z a b)
    (hs : z.support.card + a.support.card + b.support.card ≤ m)
    (hc : cost m d < c.natAbs) : z ∈ Boundary (SquareGL F r) d := by
  have hz : z ∈ Primitive (SquareGL F r) d :=
    ⟨⟨h.1, h.2.2.2.1⟩, a, h.2.1, h.2.2.2.2.1⟩
  have e := (Certificates.fits_iff (Integral.object F d) ⟨z, hz⟩).mp (padded u h hs hc)
  exact (pcl_zero d ⟨z, hz⟩).mp ((map_eq_zero_iff _ hinj).mp e)

/-- For a circuit that survives stabilization, the number of scalar
values admitting any nonzero relation on the same slots is bounded by
the size of the cycle support. In positive even degree the bound is strict. -/
theorem selective (u : r ≤ wedgeRank r)
    (h : Witness d ((wedge r).gl F) (SquareGL.pad F u) c z a b)
    (hc : Circuit d ((wedge r).gl F) (SquareGL.pad F u) c z a b)
    (hn : ¬ Certificates.FitsAfterPadding (operations F)
      (⟨z, ⟨h.1, h.2.2.2.1⟩, a, h.2.1, h.2.2.2.2.1⟩ : Primitive (SquareGL F r) d)) :
    ∃ T : Finset ℤ, (∀ t, t ∈ T ↔
      SixPoint.RankDrop.Singular d ((wedge r).gl F) (SquareGL.pad F u) z a b t) ∧
      T.card ≤ z.support.card ∧ (0 < d → Even d → T.card < z.support.card) := by
  have hz : z ∈ Primitive (SquareGL F r) d :=
    ⟨⟨h.1, h.2.2.2.1⟩, a, h.2.1, h.2.2.2.2.1⟩
  apply SixPoint.RankDrop.exceptional (stableKernel F d r) (stableKernel F d (wedgeRank r))
    boundary_kernel wedge_preserves (pad_reflects u) hc
  intro hk
  exact hn ((Certificates.fits_iff (Integral.object F d) ⟨z, hz⟩).mpr ((mem_kernel hz).mp hk))

/-- Testing as many distinct scalars as cycle terms suffices to certify
stable vanishing in positive even degree. Only the original relation
needs to be a circuit. -/
theorem padded_of_many (u : r ≤ wedgeRank r) (hd : 0 < d) (he : Even d)
    (h : Witness d ((wedge r).gl F) (SquareGL.pad F u) c z a b)
    (hc : Circuit d ((wedge r).gl F) (SquareGL.pad F u) c z a b)
    (T : Finset ℤ) (hs : z.support.card ≤ T.card)
    (ht : ∀ t ∈ T, SixPoint.RankDrop.Singular d ((wedge r).gl F) (SquareGL.pad F u) z a b t) :
    Certificates.FitsAfterPadding (operations F)
      (⟨z, ⟨h.1, h.2.2.2.1⟩, a, h.2.1, h.2.2.2.2.1⟩ : Primitive (SquareGL F r) d) := by
  by_contra hn
  obtain ⟨U, hU, _, hb⟩ := selective u h hc hn
  have sub : T ⊆ U := fun t hi => (hU t).mpr (ht t hi)
  exact (hb hd he).not_ge (hs.trans (Finset.card_le_card sub))

#print axioms mem_kernel
#print axioms boundary_kernel
#print axioms pad_reflects
#print axioms wedge_preserves
#print axioms padded
#print axioms fixed
#print axioms selective
#print axioms padded_of_many

end WeightProof.StablePencil
