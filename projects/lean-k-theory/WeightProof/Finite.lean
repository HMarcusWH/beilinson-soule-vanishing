module

public import WeightProof.Cyclic
public import WeightProof.FiniteStage
public import WeightProof.Certificates

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof

/-!
Transfer to the homogeneous resolution over a finite group, then
pass to directed unions using finite support of both witnesses.
-/

variable {G : Type} [Group G] {d : ℕ}

section

variable [Fintype G]

def totalShift : Chain G →ₗ[ℚ] Chain G := ∑ a : G, shift a

theorem total_apply (z : Chain G) : totalShift z = ∑ a : G, shift a z :=
  LinearMap.sum_apply ..

theorem total_translate (t : G) (z : Chain G) : totalShift (shift t z) = totalShift z := by
  rw [total_apply, total_apply]
  simp only [← shift_mul]
  exact Equiv.sum_comp (Equiv.mulLeft t) fun a => shift a z

theorem total_normalize (z : Chain G) : totalShift (N z) = totalShift z := by
  rw [expand z]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro s _
  rw [N_one]
  have e : one s.core = shift s.head⁻¹ (one s) := (send_one (· * s.head⁻¹) s).symm
  rw [e,total_translate]

theorem finite_boundary (hd : 0 < d) {z : Chain G} (hz : z ∈ Cycle G d) :
    z ∈ Boundary G d := by
  have hm : totalShift z ∈ Degree G d := by
    rw [total_apply]
    exact (Degree G d).sum_mem fun _ _ => send_degree _ (graded_le hz.1)
  have hc : raw (totalShift z) = 0 := by
    have e : N (raw z) = 0 := by rw [← bd_eq]; exact hz.2
    have h : totalShift (raw z) = 0 := by rw [← total_normalize, e, map_zero]
    rw [total_apply] at h ⊢
    rw [map_sum]
    simp only [shift, raw_send]
    exact h
  have hn : N (totalShift z) = (Fintype.card G:ℚ) • z := by
    rw [total_apply, map_sum]
    simp only [shift, N_send, N_eq hz.1, Finset.sum_const, Finset.card_univ,
      Nat.cast_smul_eq_nsmul]
  have H : (Fintype.card G:ℚ) • z ∈ Boundary G d := by
    refine ⟨_, N_graded (cone_degree 1 hm), ?_⟩
    rw [bd_N, bd_eq, raw_fills hd hm hc, hn]
  have hnz : (Fintype.card G:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [inv_smul_smul₀ hnz] using (Boundary G d).smul_mem (Fintype.card G:ℚ)⁻¹ H

end

theorem locally_finite_zero
    (lf : ∀ S : Finset G, Finite (Subgroup.closure (S : Set G)))
    (hd : 0 < d) (x : Prim G d) : x = 0 := by
  obtain ⟨S, y, rfl⟩ := finite_stage x
  let _ := lf S
  let _ := Fintype.ofFinite (Subgroup.closure (S : Set G))
  obtain ⟨z, rfl⟩ := pcl_surj d y
  rw [(pcl_zero d z).mpr (finite_boundary hd z.prop.1), map_zero]

open Certificates

theorem locally_finite_test {R : Type} [CommRing R]
    (lf : ∀ r (S : Finset (SquareGL R r)), Finite (Subgroup.closure (S : Set (SquareGL R r))))
    (hd : 0 < d) (P : Operations R) (q lower : ℕ) : Test P d q lower := by
  intro r _ z _
  let f := P.pad (le_refl r)
  have hb := (pcl_zero d z).mp (locally_finite_zero (lf r) hd (pcl d z))
  exact ⟨r, le_rfl, push_boundary f hb⟩

theorem finite_ring_test (R : Type) [CommRing R] [Finite R]
    (hd : 0 < d) (q lower : ℕ) : Test (PolyRep.operations R) d q lower :=
  locally_finite_test (fun _ _ => by infer_instance) hd _ q lower

end WeightProof
