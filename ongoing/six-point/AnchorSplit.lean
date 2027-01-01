import AnchorComponent

/-!
Each simplex contributes to exactly one summand after subtracting
the common constant chain. Consequently at least one of the individual
loop groups has nonzero image in any quotient detecting the target.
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

variable {a b e g h k l r : H}

def roots (U : Subgroup H) (d : ℕ) (x : Chain H) :=
  (liftFace U (d+1) x).support.image fun s => root U d x s.head

private theorem piece (ρ : H →* F) (hx : x ∈ Degree H (d+1)) {s : Slat H}
    (hs : s ∈ (liftFace U (d+1) x).support) (r : H) :
    send (chartAt ρ U d x r) (one s) =
      if root U d x s.head = r then send (chart ρ U d x) (one s)
      else send (fun _ => (1 : F)) (one s) := by
  have hh : s.head ∈ entries s := by
    cases s with
    | tip a => exact Finset.mem_singleton_self _
    | add a t => exact Finset.mem_insert_self _ _
  have he (v) (hv : v ∈ entries s) : root U d x v = root U d x s.head :=
    root_eq (.stay (pure_lift U hx hs _ hv _ hh))
  split
  · rename_i h
    exact send_ext (within_one (Finset.Subset.refl _))
      (fun v hv => by rw [chartAt,he v hv,ite_eq_left h])
  rename_i h
  exact send_ext (within_one (Finset.Subset.refl _))
    (fun v hv => by rw [chartAt,he v hv,ite_eq_right h])

theorem component_sum (ρ : H →* F) (U : Subgroup H) (hx : x ∈ Degree H (d+1)) :
    let y := liftFace U (d+1) x
    let C := N (send (fun _ => (1 : F)) y)
    (∑ r ∈ roots U d x, (contribution ρ U d x r - C)) =
      push ρ (N (flow U (d+1) x)) - C := by
  dsimp only [contribution]
  rw [← N_lift,← chart_image (chart_compatible ρ U hx)]
  rw [expand (liftFace U (d+1) x)]
  simp only [map_sum,map_smul,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_eq_single (root U d x s.head)]
  · rw [piece ρ hx hs,ite_eq_left rfl]
  · intro r _ h
    rw [piece ρ hx hs,ite_eq_right (Ne.symm h),sub_self]
  intro hn
  exact (hn (Finset.mem_image_of_mem _ hs)).elim

def Detected (W : Submodule ℚ (Chain F)) (K' : Subgroup F) (d m : ℕ) : Prop :=
  ∃ z ∈ Cycle K' d, push K'.subtype z ∉ W ∧ z.support.card ≤ m

theorem detect (hd : 3 ≤ d) {ρ : H →* F} {t : Chain H}
    (hx : x ∈ Degree H (d+1)) (ht : t ∈ Cycle H d)
    (h0 : liftFace U d (bd x) = 0)
    (hb : N (alternate d (select U (bd x))) = N (alternate d t))
    {W : Submodule ℚ (Chain F)} (hw : Boundary F d ≤ W) (hn : push ρ t ∉ W) :
    ∃ r ∈ roots U d x, Detected W ((loops U d x r).map ρ) d
      (x.support.card * flowCost (d+1)) := by
  by_contra! h
  let C := N (send (fun _ => (1 : F)) (liftFace U (d+1) x))
  have hc : C ∈ W := hw (constant_boundary F hd hx h0)
  have he (r) (hr : r ∈ roots U d x) : contribution ρ U d x r - C ∈ W := by
    obtain ⟨z,hz,eq,sz⟩ := component_origin hd ρ hx h0 r
    have hm : push ((loops U d x r).map ρ).subtype z ∈ W := by
      by_contra hz'
      exact h r hr ⟨z,hz,hz',sz⟩
    have := W.add_mem (hw eq) hm
    rw [sub_add_cancel] at this
    exact W.sub_mem this hc
  have hsum := W.sum_mem he
  rw [show (∑ r ∈ roots U d x, (contribution ρ U d x r - C)) =
      push ρ (N (flow U (d+1) x)) - C from component_sum ρ U hx] at hsum
  obtain ⟨v,hv,ev⟩ := difference_boundary hx ht hb
  have hm : push ρ t - push ρ (N (flow U (d+1) x)) ∈ Boundary F d :=
    ⟨_,push_graded ρ hv,by rw [bd_push,ev,map_sub]⟩
  have hh := W.add_mem (hw hm) (W.add_mem hsum hc)
  rw [sub_add_cancel,sub_add_cancel] at hh
  exact hn hh

#print axioms component_sum
#print axioms detect

end WeightProof.Anchor
