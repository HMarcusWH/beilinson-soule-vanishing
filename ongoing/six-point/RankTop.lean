import RankCube

/-!
The obstruction evaluated in degree zero is invariant under the group. A swap or a secondary corner forces cancellation.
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

variable {D : Subgroup G} {I : Set G} {A : List (V × V)} {z : Chain G}

theorem signed_jump {M : Type} [AddCommGroup M] {t : List V → M} (hs : Signed t)
    (v x : V) (I J : List V) :
    t (v::(I ++ x::J)) = -t (x::(I ++ v::J)) := by
  induction I generalizing t with
  | nil => exact hs [] x v J
  | cons a I ih =>
    have hv : t (v::a::(I ++ x::J)) = -t (a::v::(I ++ x::J)) := hs [] a v _
    have hx : t (a::x::(I ++ v::J)) = -t (x::a::(I ++ v::J)) := hs [] x a _
    have ha := ih (signed_cons hs a)
    simp only [List.cons_append,hv,ha,hx,neg_neg]

theorem variation_isolate {M : Type} [AddCommGroup M] {t : List V → M}
    (he : ∀ K, corner A K → ∀ p ∈ A, p.2 ∈ K → t K = 0) :
    variation t A = t (A.map Prod.fst) := by
  induction A generalizing t with
  | nil => rfl
  | cons a A ih =>
    obtain ⟨x,y⟩ := a
    have hh := variation_zero (h := fun K => t (y::K)) (A := A)
      (fun K hK => he _ ⟨y,K,rfl,.inr rfl,hK⟩ (x,y) (by simp) (by simp))
    rw [variation,hh,sub_zero]
    exact ih fun K hK p hp h => he _ ⟨x,K,rfl,.inl rfl,hK⟩ p
      (List.mem_cons_of_mem _ hp) (List.mem_cons_of_mem _ h)

theorem top_move (hd : 0 < d) (ht : Ladder B f d 0 g)
    (hl : Full B (d+1) L) (a : G) (hz : z ∈ Degree G 0) :
    faces g (move B a L) z = faces g L z := by
  cases d with
  | zero => omega
  | succ p =>
    have hh := ladder_closed ht (move_full B hl a) _ (show tube a z ∈ Degree G 1 from
      prism_mem _ _ hz)
    rw [tube_raw,raw_zero hz,map_zero,sub_zero,map_sub,
      natural_faces (ladder_natural ht),sub_eq_zero] at hh
    exact hh.symm

theorem top_swap (hd : 0 < d) (ht : Ladder B f d 0 g) (v x : V) (I J : List V)
    (hl : Full B (d+1) (v::(I ++ x::J))) (a : G)
    (ha : move B a (v::(I ++ x::J)) = x::(I ++ v::J)) (hz : z ∈ Degree G 0) :
    faces g (v::(I ++ x::J)) z = 0 := by
  have hh := top_move hd ht hl a hz
  rw [ha,signed_jump (signed_faces (ladder_signed ht)) x v I J,LinearMap.neg_apply] at hh
  linarith

#print axioms signed_jump
#print axioms variation_isolate
#print axioms top_move
#print axioms top_swap

end WeightProof.Frame
