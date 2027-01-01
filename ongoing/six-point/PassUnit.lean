import GridCross
import PassBox

/-!
The external product with a vertex acts as the identity on homology.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pass

variable {G P H J : Type} {d p q : ℕ}


open WeightProof.Grid




def alone (d : ℕ) : Chain G →ₗ[ℚ] Chain G :=
  (send Prod.snd).comp ((back d).comp (rect (one (tip ()))))

theorem alone_eq (d : ℕ) (x : Chain G) : alone d x =
    send Prod.snd (back d (rect (one (tip ())) x)) := rfl

theorem alone_along (f : H → J) (g : G → P) (d : ℕ) (x : Chain H) (y : Chain G) :
    send (Prod.map f g) (back d (rect x y)) = back d (rect (send f x) (send g y)) := by
  rw [← back_along,along,box_rect]

theorem alone_mem {x : Chain G} (hx : x ∈ Degree G d) :
    rect (one (tip ())) x ∈ Total (Unit) G d := by
  simpa only [len,zero_add] using rect_total (one_mem (tip ())) hx

theorem alone_degree {x : Chain G} (hx : x ∈ Degree G d) : alone d x ∈ Degree G d :=
  send_degree _ (back_degree (alone_mem hx))

theorem alone_raw {x : Chain G} (hx : x ∈ Degree G d) : raw (alone d x) = alone (d-1) (raw x) := by
  rw [alone_eq,raw_send,back_differential (alone_mem hx),differential_rect,
    raw_zero (one_mem _),parity_apply (one_mem _),len,pow_zero,one_smul,
    map_zero,LinearMap.zero_apply,zero_add]
  rfl

theorem alone_zero {x : Chain G} (hx : x ∈ Degree G 0) : alone 0 x = x := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h : s.len = 0 := (Finsupp.mem_supported _ _).mp hx hs
  cases s with
  | tip a => simp [alone,rect_one,back_zero,head,aug_cell,ε_one,aug,send_one,Slat.map]
  | add a t => contradiction

variable [Group G]

theorem alone_shift (a : G) (x : Chain G) (d : ℕ) :
    alone d (shift a x) = shift a (alone d x) := by
  have he := alone_along (id : Unit → Unit) (· * a) d (one (tip ())) x
  rw [send_id] at he
  rw [alone_eq,alone_eq,shift,← he,send_send,send_send]
  rfl

theorem alone_comparison (H : Type) [Group H] (d : ℕ) :
    ∃ p q : Chain H →ₗ[ℚ] Chain H,
      Equivariant (MonoidHom.id _) p ∧ Equivariant (MonoidHom.id _) q ∧
      (∀ x ∈ Degree _ d, q x ∈ Degree _ (d+1)) ∧
      ∀ x ∈ Degree _ d, raw (q x) = x - alone d x - p (raw x) := by
  induction d with
  | zero =>
    exact ⟨0,0,by intro a x;simp,by intro a x;simp,
      fun x _ => by simp,fun x hx => by simp [alone_zero hx]⟩
  | succ d ih =>
    obtain ⟨p,q,_,hq,hm,he⟩ := ih
    let e : Chain H →ₗ[ℚ] Chain H :=
      LinearMap.id - alone (d+1) - q.comp raw
    have hs : Straight (MonoidHom.id _) (d+1) e := by
      constructor
      · intro x hx
        exact (Degree _ _).sub_mem ((Degree _ _).sub_mem hx (alone_degree hx)) (hm _ (raw_degree hx))
      · intro x hx
        simp only [e,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
          map_sub,alone_raw hx,he _ (raw_degree hx),raw_raw,map_zero,Nat.add_sub_cancel,
          sub_zero,sub_self]
      intro x _ a
      have hh : raw (shift a x) = shift a (raw x) := raw_send _ _
      simp only [e,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
        hh,hq a (raw x),alone_shift,map_sub,MonoidHom.id_apply]
    obtain ⟨f,hf,hg,hb⟩ := correct (Nat.succ_pos d) hs
    exact ⟨q,f,hq,hf,hg,hb⟩

theorem alone_cycle {x : Chain G} (hx : x ∈ Cycle _ d) :
    x - N (alone d x) ∈ Boundary _ d := by
  obtain ⟨p,q,hp,_,hm,he⟩ := alone_comparison G d
  have hh := through_N p (fun a => ⟨a,hp a⟩) (raw x)
  have h0 : N (raw x) = 0 := by rw [← bd_eq];exact hx.2
  refine ⟨N (q x),N_graded (hm _ (graded_le hx.1)),?_⟩
  rw [bd_N,bd_eq,he _ (graded_le hx.1),map_sub,map_sub,← hh,h0,map_zero,map_zero,
    sub_zero,N_eq hx.1]

#print axioms alone_eq
#print axioms alone_along
#print axioms alone_mem
#print axioms alone_degree
#print axioms alone_raw
#print axioms alone_zero
#print axioms alone_shift
#print axioms alone_comparison
#print axioms alone_cycle

end WeightProof.Pass
