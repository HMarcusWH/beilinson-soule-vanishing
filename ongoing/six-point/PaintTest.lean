import PaintTrace
import PaintFree

/-!
Alternating configuration cocycles on admissible lists. One and the same cocycle reads every cycle through every simultaneous choice of rows.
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

structure Config (B : Design G V) (d : ℕ) (t : List V → ℚ) : Prop where
  sign : Signed t
  inv : ∀ L, Full B (d+1) L → ∀ u, t (move B u L) = t L
  closed : ∀ L, Full B (d+2) L → faces t L = 0

def scalarRow (G : Type) (t : List V → ℚ) : Row G V :=
  fun K => t K • ε

def sample (g : Row G V) (K : List V) := faces g K (one (tip 1))

theorem sample_config (hd : 0 < d) (ht : Ladder B f d 0 g) : Config B d (sample g) := by
  constructor
  · intro I x y L
    rw [sample,sample,signed_faces (ladder_signed ht),LinearMap.neg_apply]
  · intro K hk u
    exact top_move hd ht hk u (Finsupp.single_mem_supported _ _ rfl)
  · intro K _
    unfold sample
    rw [← faces_at,faces_sq,LinearMap.zero_apply]

theorem sample_eq (hd : 0 < d) (ht : Ladder B f d 0 g) (hl : Full B (d+1) L)
    (hz : z ∈ Degree G 0) : scalarRow G (sample g) L z = faces g L z := by
  cases d with
  | zero => omega
  | succ p =>
    have hh := ladder_closed ht hl _ (cone_degree 1 hz)
    rw [raw_cone,raw_zero hz,map_zero,sub_zero,map_sub,map_smul,sub_eq_zero] at hh
    rw [scalarRow,LinearMap.smul_apply,sample,smul_eq_mul,mul_comm]
    exact hh.symm

def evaluate (B : Design G V) (b : V) (A : List V) (t : List V → ℚ) (z : Chain G) :=
  reading B b A (scalarRow G t) z

theorem read_top (hd : 0 < d) (ht : Ladder B f d 0 g) (hz : z ∈ Cycle G d)
    (hw : Within S z) (hp : A.length = d) (ha : Ready B S (A ++ [b])) :
    evaluate B b A (sample g) z = f z := by
  refine Eq.trans ?_ (read_ladder ht hz hw hp ha)
  refine read_congr (q := 0) (by rw [hp,zero_add]; exact graded_le hz.1) hw ?_
  intro K hk x hx _
  exact sample_eq hd ht ⟨ready_good ha hk,by rw [pool_length hk,List.length_append,hp];rfl⟩ hx

def Represents (B : Design G V) (d : ℕ) (t : List V → ℚ) (f : Form G) :=
  ∀ z ∈ Cycle G d, ∀ S, Within S z → ∀ (A : List V) (b : V),
    A.length = d → Ready B S (A ++ [b]) → evaluate B b A t z = f z

theorem represent (hd : 0 < d) (hr : CanRise B d) (ho : Ordered B) (hb : Base B 1 L)
    (hf : Global f) (hk : Kills (fixers B L) d f) :
    ∃ t, Config B d t ∧ Represents B d t f := by
  obtain ⟨g,hg⟩ := make_ladder hd hr ho hb hf hk
  exact ⟨_,sample_config hd hg,fun _ hz _ hw _ _ hp ha => read_top hd hg hz hw hp ha⟩

#print axioms sample_config
#print axioms sample_eq
#print axioms read_top
#print axioms represent

end WeightProof.Frame
