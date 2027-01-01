import PaintRecover
import FrameInject

/-!
Exact criterion for coming from the one-point stabilizer by evaluating configuration cocycles. The tests are independent of choices even before one requires them all to vanish.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {B : Design G V} {h g : Row G V} {L : List V} {f : Form G}

variable {S : Finset G} {A : List V} {a b : V} {z : Chain G}

open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate

open WeightProof.Grid

variable {t : List V → ℚ} {μ : (V → ℚ) →ₗ[ℚ] ℚ}

def ClearAt (B : Design G V) (d : ℕ) (b : V) (A : List V) (z : Chain G) : Prop :=
  ∀ t, Config B d t → evaluate B b A t z = 0

theorem clear_of (hd : 0 < d) (hr : room B (d+1)) (hb : Full B 1 L)
    (hz : z ∈ Cycle G d) (hw : Within S z) (hp : A.length = d)
    (ha : Ready B S (A ++ [b]))
    (hm : cl d ⟨z,hz⟩ ∈ LinearMap.range (fwd d (fixers B L).subtype)) : ClearAt B d b A z := by
  intro t ht
  obtain ⟨f,hf,hk,he⟩ := recover hr hd hb ht
  rw [he z hz S hw A b hp ha]
  let K := fixers B L
  obtain ⟨y,hy⟩ := hm
  obtain ⟨x,rfl⟩ := cl_surj d y
  let w : Cycle G d := ⟨push K.subtype x.val,push_cycle _ x.property⟩
  have hh : (⟨z,hz⟩ : Cycle G d) - w ∈ LinearMap.ker (cl d (G := G)) := by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact hy.symm
  obtain ⟨u,hu,hu'⟩ := (cl_zero d _).mp hh
  have hx : f (push K.subtype x.val) = 0 := by
    apply hk _ (send_degree _ (graded_le x.property.1))
    have hg := Shear.normal_difference K (raw x.val)
    rw [← bd_eq,show bd x.val = 0 from x.property.2,map_zero,zero_sub] at hg
    rw [raw_send]
    exact (Submodule.neg_mem_iff _).mp hg
  have hh' : f (z - push K.subtype x.val) = 0 := by
    change bd u = z - push K.subtype x.val at hu'
    rw [← hu',bd_eq,global_N hf]
    apply hk _ (raw_degree (graded_le hu))
    rw [raw_raw]
    exact zero_mem _
  rwa [map_sub,hx,sub_zero] at hh'

theorem clear_mem (hd : 0 < d) (hr : CanRise B d) (ho : Ordered B) (hb : Base B 1 L)
    (hz : z ∈ Cycle G d) (hw : Within S z) (hp : A.length = d)
    (ha : Ready B S (A ++ [b])) (ht : ClearAt B d b A z)
    {W : Submodule ℚ (Chain G)} (hu : Boundary _ d ≤ W)
    (hi : ∀ x ∈ Cycle (fixers B L) d, push (fixers B L).subtype x ∈ W) : z ∈ W := by
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro ℓ
  let f : Form G := ℓ.comp (W.mkQ.comp N)
  have hf : Global f := by
    intro a y
    simp only [f,shift,LinearMap.comp_apply,N_send]
  have hk : Kills (fixers B L) d f := by
    intro y hy he
    obtain ⟨x,hx,hx',_⟩ := from_subgroup hy he
    have hh := W.add_mem (hu hx') (hi x hx)
    rw [sub_add_cancel] at hh
    change ℓ (W.mkQ (N y)) = 0
    rw [show W.mkQ (N y) = 0 from (Submodule.Quotient.mk_eq_zero W).mpr hh,map_zero]
  obtain ⟨t,hc,he⟩ := represent hd hr ho hb hf hk
  have hh := ht t hc
  rw [he z hz S hw A b hp ha] at hh
  change ℓ (W.mkQ (N z)) = 0 at hh
  rwa [N_eq hz.1] at hh

theorem exact_at (hd : 0 < d) (hr : room B (d+1)) (hs : CanRise B d) (ho : Ordered B)
    (hb : Base B 1 L) (hz : z ∈ Cycle G d) (hw : Within S z) (hp : A.length = d)
    (ha : Ready B S (A ++ [b])) :
    ClearAt B d b A z ↔ cl d ⟨z,hz⟩ ∈ LinearMap.range (fwd d (fixers B L).subtype) := by
  refine ⟨fun ht => ?_,clear_of hd hr hb.1 hz hw hp ha⟩
  rw [← chain_iff hz]
  refine clear_mem hd hs ho hb hz hw hp ha ht (chain_boundary _) ?_
  intro x hx
  rw [chain_iff (push_cycle _ hx)]
  exact ⟨cl _ ⟨x,hx⟩,rfl⟩

theorem choice_independent (hr : room B (d+1)) (hd : 0 < d) (hb : Full B 1 L)
    (ht : Config B d t) (hz : z ∈ Cycle G d) (hw : Within S z) (hp : A.length = d)
    (ha : Ready B S (A ++ [b])) {A' : List V} {b' : V} {S' : Finset G}
    (hw' : Within S' z) (hp' : A'.length = d) (ha' : Ready B S' (A' ++ [b'])) :
    evaluate B b A t z = evaluate B b' A' t z := by
  obtain ⟨f,_,_,he⟩ := recover hr hd hb ht
  rw [he z hz S hw A b hp ha,he z hz S' hw' A' b' hp' ha']

#print axioms clear_of
#print axioms clear_mem
#print axioms exact_at
#print axioms choice_independent

end WeightProof.Frame
