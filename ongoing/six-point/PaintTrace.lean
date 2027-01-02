import PaintRead
import PaintPalette

/-!
The finite calculation depends only on the translated list of choices. It recovers the original functional on the given cycle.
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

theorem paint_congr (hu : ∀ u ∈ S, ∀ x ∈ Degree G q, Within S x →
      h (B.act u a::L) x = g (B.act u a::L) x)
    (hz : z ∈ Degree G q) (hw : Within S z) :
    paint B a h L z = paint B a g L z := by
  rw [expand z,map_sum,map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_smul,map_smul,paint_one,paint_one,hu s.head (hw s hs (mem_entries.mpr (vertex_head s)))
    (one s) (Finsupp.single_mem_supported _ _ ((Finsupp.mem_supported _ _).mp hz hs))
    (within_one (hw s hs))]

theorem read_congr (hz : z ∈ Degree G (q+A.length)) (hw : Within S z)
    (he : ∀ K ∈ pool B S (A ++ [b]), ∀ x ∈ Degree G q, Within S x → h K x = g K x) :
    reading B b A h z = reading B b A g z := by
  induction A generalizing q h g with
  | nil =>
    exact paint_congr (fun _ hu => he _ (pool_cons hu (by simp [pool]))) hz hw
  | cons a A ih =>
    rw [reading,reading]
    refine ih (q := q+1) (by rwa [show q+1+A.length=q+(a::A).length by simp;omega]) ?_
    intro K hK x hx hw'
    exact paint_congr (fun _ hu => he _ (pool_cons hu hK)) (raw_degree hx) (within_raw hw')

theorem read_ladder (ht : Ladder B f p q g) (hz : z ∈ Cycle G (p+q))
    (hw : Within S z) (hp : A.length = p) (ha : Ready B S (A ++ [b])) :
    reading B b A (faces g) z = f z := by
  induction ht generalizing A with
  | start d hf =>
    have := List.length_eq_zero_iff.mp hp
    subst A
    exact read_initial B b _ z
  | @next p q h g ht hn _ he ih =>
    cases A with
    | nil => simp at hp
    | cons a A =>
      have hl := Nat.succ.inj hp
      have hy : z ∈ Cycle G (p+(q+1)) := by rwa [show p+(q+1)=p+1+q by omega]
      rw [read_boundary hz hn]
      have ht' : Ready B S (A ++ [b]) := ha.1
      refine Eq.trans ?_ (ih hy hl ht')
      refine read_congr (q := q+1) (by rw [hl,Nat.add_comm];exact graded_le hy.1) hw ?_
      intro K hk x hx _
      exact he K ⟨ready_good ht' hk,by rw [pool_length hk,List.length_append,hl];simp⟩ _ hx

#print axioms paint_congr
#print axioms read_congr
#print axioms read_ladder

end WeightProof.Frame
