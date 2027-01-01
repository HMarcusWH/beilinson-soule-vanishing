import GridFront
import GridBack
import AnchorNull

/-!
The composite of the two comparison maps is equivariantly homotopic to
the identity. Only this direction of the comparison is needed.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace WeightProof.Grid

variable {G H I J P Q : Type} {d p q : ℕ}

open WeightProof.Modular WeightProof.Anchor

def turn (d : ℕ) : Chain (G × H) →ₗ[ℚ] Chain (G × H) := (back d).comp (front d)

theorem turn_degree {x : Chain (G × H)} (hx : x ∈ Degree _ d) : turn d x ∈ Degree _ d :=
  back_degree (front_total hx)

theorem turn_raw {x : Chain (G × H)} (hx : x ∈ Degree _ d) :
    raw (turn d x) = turn (d-1) (raw x) := by
  rw [turn,turn,LinearMap.comp_apply,LinearMap.comp_apply,
    back_differential (front_total hx),front_raw hx]

theorem turn_zero {x : Chain (G × H)} (hx : x ∈ Degree _ 0) : turn 0 x = x := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h : s.len = 0 := (Finsupp.mem_supported _ _).mp hx hs
  cases s with
  | tip a => simp [turn,front_zero,back_zero,head,aug_cell,ε_one,aug]
  | add a t => contradiction

variable [Group G] [Group H]

theorem turn_shift (a : G × H) (x : Chain (G × H)) (d : ℕ) :
    turn d (shift a x) = shift a (turn d x) := by
  change back d (front d (send (Prod.map (· * a.1) (· * a.2)) x)) = _
  rw [front_send,back_along]
  rfl

theorem comparison (G H : Type) [Group G] [Group H] (d : ℕ) :
    ∃ p q : Chain (G × H) →ₗ[ℚ] Chain (G × H),
      Equivariant (MonoidHom.id _) p ∧ Equivariant (MonoidHom.id _) q ∧
      (∀ x ∈ Degree _ d, q x ∈ Degree _ (d+1)) ∧
      ∀ x ∈ Degree _ d, raw (q x) = x - turn d x - p (raw x) := by
  induction d with
  | zero =>
    exact ⟨0,0,by intro a x;simp,by intro a x;simp,
      fun x _ => by simp,fun x hx => by simp [turn_zero hx]⟩
  | succ d ih =>
    obtain ⟨p,q,_,hq,hm,he⟩ := ih
    let e : Chain (G × H) →ₗ[ℚ] Chain (G × H) :=
      LinearMap.id - turn (d+1) - q.comp raw
    have hs : Straight (MonoidHom.id _) (d+1) e := by
      constructor
      · intro x hx
        exact (Degree _ _).sub_mem ((Degree _ _).sub_mem hx (turn_degree hx)) (hm _ (raw_degree hx))
      · intro x hx
        simp only [e,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
          map_sub,turn_raw hx,he _ (raw_degree hx),raw_raw,map_zero,Nat.add_sub_cancel,
          sub_zero,sub_self]
      intro x _ a
      have hh : raw (shift a x) = shift a (raw x) := raw_send _ _
      simp only [e,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
        hh,hq a (raw x),turn_shift,map_sub,MonoidHom.id_apply]
    obtain ⟨f,hf,hg,hb⟩ := correct (Nat.succ_pos d) hs
    exact ⟨q,f,hq,hf,hg,hb⟩

theorem retract_cycle {x : Chain (G × H)} (hx : x ∈ Cycle _ d) :
    x - N (turn d x) ∈ Boundary _ d := by
  obtain ⟨p,q,hp,_,hm,he⟩ := comparison G H d
  have hh := through_N p (fun a => ⟨a,hp a⟩) (raw x)
  have h0 : N (raw x) = 0 := by rw [← bd_eq];exact hx.2
  refine ⟨N (q x),N_graded (hm _ (graded_le hx.1)),?_⟩
  rw [bd_N,bd_eq,he _ (graded_le hx.1),map_sub,map_sub,← hh,h0,map_zero,map_zero,
    sub_zero,N_eq hx.1]

#print axioms turn_degree
#print axioms turn_raw
#print axioms turn_zero
#print axioms turn_shift
#print axioms comparison
#print axioms retract_cycle

end WeightProof.Grid
