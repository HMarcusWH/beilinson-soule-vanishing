import FrameDescent
import PolarLambda

/-!
The one-mark stabilizer generates rational homology under the
exchange hypotheses. The formulation permits simultaneous tests
modulo an arbitrary linear subspace containing boundaries.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {B : Design G V} {h g : Row G V} {L : List V}

def Global (f : Form G) := ∀ (a : G) x, f (shift a x) = f x

theorem global_N {f : Form G} (hf : Global f) (x : Chain G) : f (N x) = f x := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : N (one s) = shift s.head⁻¹ (one s) := by
    rw [N_one,shift,send_one]
    rfl
  rw [he,hf _ _]

theorem constant_flat (B : Design G V) (f : Form G) : Flat B 1 (fun _ => f) := by
  intro K hK
  have he := hK.2
  match K with
  | [] | [_] | _::_::_::_ => simp at he
  | [a,b] => rw [faces,faces,faces,sub_zero,sub_self]

theorem global_integrate (hd : 0 < d) (hr : room B d) (hs : Exchanges B d)
    (hb : Base B 1 L) {f : Form G} (hf : Global f) (hk : Kills (fixers B L) d f) :
    ∃ b : Form G, Global b ∧ ∀ x ∈ Degree G d, b (raw x) = f x := by
  cases d with
  | zero => omega
  | succ q =>
    have hn : Natural B (fun _ => f) := fun a _ x => hf a x
    obtain ⟨g,hg,he⟩ := integrate_orbit hb hn hk
    have hg' : Skew B 1 g := fun _ _ h => False.elim (by omega)
    obtain ⟨t,ht,ht',hi⟩ := erase hr hs (by decide : 0 < 1) (by omega)
      (constant_flat B f) hg hg' he
    obtain ⟨μ,hμ⟩ := generic_eval hr
    let b := insertMark B μ t
    have eq : b [] = t L := by
      have hh : faces b L = t L := faces_insert hμ hd ht' hb.1
      have h := hb.1.2
      match L with
      | [] | _::_::_ => simp at h
      | [_] => rwa [faces,faces,sub_zero] at hh
    refine ⟨b [],fun a x => natural_insert μ ht a [] x,?_⟩
    rw [eq]
    exact hi L hb.1

theorem stabilizer_span (hd : 0 < d) (hr : room B d) (hs : Exchanges B d)
    (hb : Base B 1 L) {W : Submodule ℚ (Chain G)} (hw : Boundary G d ≤ W)
    (hi : ∀ z ∈ Cycle (fixers B L) d, push (fixers B L).subtype z ∈ W) :
    Cycle G d ≤ W := by
  intro x hx
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro ℓ
  let f : Form G := ℓ.comp (W.mkQ.comp N)
  have hf : Global f := by
    intro a y
    simp only [f,shift,LinearMap.comp_apply,N_send]
  have hk : Kills (fixers B L) d f := by
    intro y hy he
    obtain ⟨z,hz,hz',_⟩ := from_subgroup hy he
    have hh := W.add_mem (hw hz') (hi z hz)
    rw [sub_add_cancel] at hh
    change ℓ (W.mkQ (N y)) = 0
    rw [show W.mkQ (N y) = 0 from (Submodule.Quotient.mk_eq_zero W).mpr hh,map_zero]
  obtain ⟨b,hb',he⟩ := global_integrate hd hr hs hb hf hk
  have hb0 : N (raw x) = 0 := by rw [← bd_eq];exact hx.2
  have hh := he x (graded_le hx.1)
  rw [← global_N hb',hb0,map_zero] at hh
  change ℓ (W.mkQ x) = 0
  change 0 = ℓ (W.mkQ (N x)) at hh
  rwa [N_eq hx.1,eq_comm] at hh

#print axioms global_N
#print axioms constant_flat
#print axioms global_integrate
#print axioms stabilizer_span

end WeightProof.Frame
