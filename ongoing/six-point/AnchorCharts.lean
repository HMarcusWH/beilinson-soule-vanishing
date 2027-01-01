import AnchorLinks
import AnchorTarget

/-!
The choice of local coordinates need only preserve the image in coinvariants
on each lifted simplex. Descent along matched identifications preserves
the homology class and gives a support bound in the subgroup.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

open WeightProof.Modular

variable {G H : Type} [Group G] [Group H] {d : ℕ} {U K : Subgroup H} {x : Chain H}

variable {F : Type} [Group F] {K' : Subgroup F} {f : H → F}

def Compatible (ρ : H →* F) (f : H → F) (x : Chain H) : Prop :=
  ∀ s ∈ x.support, ∃ k : F, ∀ v ∈ entries s, f v = ρ v * k

theorem chart_image {ρ : H →* F} (h : Compatible ρ f x) :
    N (send f x) = push ρ (N x) := by
  rw [← N_push]
  change N (send f x) = N (send (⇑ρ) x)
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨k,hk⟩ := h _ hs
  have ee : send f (one s) = shift k (send (⇑ρ) (one s)) := by
    rw [shift,send_send,send_one,send_one,map_ext (g := (· * k) ∘ ρ) hk]
  rw [ee,shift,N_send]

theorem chart_descent (hd : 3 ≤ d) {ρ : H →* F}
    (hx : x ∈ Degree H (d+1)) (h0 : liftFace U d (bd x) = 0)
    (hc : Compatible ρ f (liftFace U (d+1) x)) (h : Matches K' f U d x) :
    ComesFrom K' d (push ρ (N (flow U (d+1) x))) (x.support.card * flowCost (d+1)) := by
  obtain ⟨hm,cb⟩ := lift_bound U hx
  have ha := from_subgroup (send_degree _ hm) (relative_boundary hd hx h0 h)
  rw [chart_image hc,N_lift,Nat.add_sub_cancel] at ha
  obtain ⟨z,hz,he,hb⟩ := ha
  exact ⟨z,hz,he,hb.trans ((map_bound (Slat.map f) _).trans cb)⟩

theorem difference_boundary {t : Chain H} (hx : x ∈ Degree H (d+1)) (ht : t ∈ Cycle H d)
    (hb : N (alternate d (select U (bd x))) = N (alternate d t)) :
    t - N (flow U (d+1) x) ∈ Boundary H d := by
  obtain ⟨p,hp,ep,_⟩ := alternate_homotopy ht
  have hm := (alternate_degree (select_degree U hx).1).1
  refine ⟨_,(Graded H _).add_mem (N_graded hm) hp,?_⟩
  rw [map_add,flow_eq,hb,ep]
  abel

theorem descend (hd : 3 ≤ d) {ρ : H →* F} {t : Chain H}
    (hx : x ∈ Degree H (d+1)) (ht : t ∈ Cycle H d)
    (h0 : liftFace U d (bd x) = 0)
    (hb : N (alternate d (select U (bd x))) = N (alternate d t))
    (hc : Compatible ρ f (liftFace U (d+1) x)) (h : Matches K' f U d x) :
    ComesFrom K' d (push ρ t) (x.support.card * flowCost (d+1)) := by
  obtain ⟨z,hz,he,hs⟩ := chart_descent hd hx h0 hc h
  obtain ⟨v,hv,ev⟩ := difference_boundary hx ht hb
  have hm : push ρ t - push ρ (N (flow U (d+1) x)) ∈ Boundary F d :=
    ⟨_,push_graded ρ hv,by rw [bd_push,ev,map_sub]⟩
  have hh := (Boundary F _).add_mem hm he
  rw [sub_add_sub_cancel] at hh
  exact ⟨z,hz,hh,hs⟩

#print axioms chart_image
#print axioms chart_descent
#print axioms difference_boundary
#print axioms descend

end WeightProof.Anchor
