import AnchorDifference

/-!
Recover a cycle from a coset projection. Alternation takes place on
raw chains. Only the normalization of its value on the target matters.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

variable {H : Type} [Group H] {d : ℕ} {U : Subgroup H} {s t : Slat H}

theorem flow_eq (U : Subgroup H) (d : ℕ) (x : Chain H) :
    N (flow U (d+1) x) =
      N (alternate d (select U (bd x))) - bd (N (alternate (d+1) (select U x))) := by
  rw [bd_N,bd_eq,bd_eq,select_N,alternate_N,alternate_raw]
  simp only [flow,edge,LinearMap.comp_apply,LinearMap.sub_apply,
    Nat.add_sub_cancel,map_sub]

def recoveryCost (d m n : ℕ) := m * altCost (d+1) + n * price d

theorem recover {x t v : Chain H} (hx : x ∈ Degree H (d+1))
    (ht : t ∈ Cycle H d) (hv : v ∈ Graded H (d+1))
    (he : bd v = N (flow U (d+1) x))
    (hb : N (alternate d (select U (bd x))) = N (alternate d t)) :
    ∃ b ∈ Graded H (d+1), bd b = t ∧
      b.support.card ≤ v.support.card + recoveryCost d x.support.card t.support.card := by
  obtain ⟨p,hp,ep,cp⟩ := alternate_homotopy ht
  obtain ⟨hm,cm⟩ := select_degree U hx
  obtain ⟨hk,ck⟩ := alternate_degree hm
  let k := N (alternate (d+1) (select U x))
  have size : k.support.card ≤ x.support.card * altCost (d+1) :=
    (map_bound core _).trans (ck.trans (Nat.mul_le_mul_right _ cm))
  refine ⟨v + (k + p), (Graded H _).add_mem hv ((Graded H _).add_mem (N_graded hk) hp), ?_, ?_⟩
  · rw [map_add,map_add,he,flow_eq,hb,ep]
    unfold k
    abel
  have add (a b : Chain H) : (a+b).support.card ≤ a.support.card + b.support.card :=
    (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le ..)
  exact (add ..).trans (Nat.add_le_add_left ((add ..).trans (Nat.add_le_add size cp)) _)

def cost (d m n : ℕ) := contractionCost d m + recoveryCost d m n

theorem fill (hd : 3 ≤ d) {x t : Chain H} (hx : x ∈ Degree H (d+1))
    (ht : t ∈ Cycle H d) (h : AlignedOn U d x) (hb : liftFace U d (bd x) = 0)
    (he : N (alternate d (select U (bd x))) = N (alternate d t)) :
    ∃ b ∈ Graded H (d+1), bd b = t ∧
      b.support.card ≤ cost d x.support.card t.support.card := by
  obtain ⟨v,hv,ev,cv⟩ := contract hd hx h hb
  obtain ⟨b,hb',eb,cb⟩ := recover hx ht hv ev he
  exact ⟨b,hb',eb,cb.trans (Nat.add_le_add_right cv _)⟩

def Thin (U : Subgroup H) (s : Slat H) : Prop :=
  ∀ x ∈ entries s, ∀ y ∈ entries s, x * y⁻¹ ∈ U → x = y

theorem no_large (ht : Thin U s) {k : ℕ} (hk : 2 ≤ k) : ¬ Large U k s := by
  rintro ⟨E,hE,hk',he⟩
  have hc : E.card ≤ 1 :=
    Finset.card_le_one.mpr (fun x hx y hy => ht x (hE hx) y (hE hy) (he x hx y hy))
  omega

theorem ignore_thin (hd : 2 ≤ d) (hs : s.len = d) (ht : Thin U s) :
    liftFace U d (one s) = 0 ∧ alternate d (select U (one s)) = 0 := by
  constructor
  · rw [lift_one]
    suffices h : flow U d (one s) = 0 by rw [h,map_zero]
    by_contra h
    obtain ⟨o,ho⟩ := active hs h
    obtain ⟨_,E,hE,hk,he,_⟩ := Finset.mem_filter.mp ho
    exact no_large ht hd ⟨E,hE,hk,he⟩
  rw [select_one]
  split
  · rename_i h
    apply alternate_kill hs
    by_contra! h'
    exact no_large ht hd ⟨entries s,Finset.Subset.refl _,h'.le,h⟩
  exact map_zero _

theorem keep_inside (d : ℕ) (hi : Inside U s) :
    liftFace U d (one s) = 0 ∧ select U (one s) = one s := by
  rw [lift_one,flow,LinearMap.comp_apply,edge_inside hi,select_one,ite_eq_left hi,map_zero,map_zero]
  exact ⟨rfl,rfl⟩

variable {G : Type} [Group G]

theorem ignore_push (hd : 2 ≤ d) {z : Chain G} (hz : z ∈ Degree G d)
    {f : G →* H} (h : ∀ s ∈ z.support, Thin U (s.map f)) :
    liftFace U d (push f z) = 0 ∧ alternate d (select U (push f z)) = 0 := by
  have ha (s) (hs : s ∈ z.support) := ignore_thin hd
    (show (Slat.map f s).len = d by rw [len_map]; exact (Finsupp.mem_supported _ _).mp hz hs)
    (h s hs)
  rw [expand z]
  simp only [map_sum,map_smul,push_one]
  exact ⟨Finset.sum_eq_zero fun s hs => by rw [(ha s hs).1,smul_zero],
    Finset.sum_eq_zero fun s hs => by rw [(ha s hs).2,smul_zero]⟩

theorem keep_push (d : ℕ) (z : Chain G) {f : G →* H} (h : f.range ≤ U) :
    liftFace U d (push f z) = 0 ∧ select U (push f z) = push f z := by
  have hi (s : Slat G) : Inside U (s.map f) := by
    unfold Inside
    rw [entries_map]
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    exact h ⟨x*y⁻¹,by rw [map_mul,map_inv]⟩
  have he (s : Slat G) := keep_inside d (hi s)
  rw [expand z]
  simp only [map_sum,map_smul,push_one]
  exact ⟨Finset.sum_eq_zero fun s _ => by rw [(he s).1,smul_zero],
    Finset.sum_congr rfl fun s _ => by rw [(he s).2]⟩

#print axioms flow_eq
#print axioms recover
#print axioms fill
#print axioms no_large
#print axioms ignore_thin
#print axioms keep_inside
#print axioms ignore_push
#print axioms keep_push

end WeightProof.Anchor
