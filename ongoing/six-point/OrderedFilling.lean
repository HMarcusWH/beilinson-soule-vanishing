import OrderedSigns
import HornSheets

/-!
Full cube reconstruction and the support of a filling at equality.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Trades

/- An invariant evaluation of a minimum balanced chain is a scalar multiple of a full alternating cube. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}

variable {r : Finset I → I → G} {p q : I → G}
variable {w : (I → G) → ℚ} {u : G} {f : Finset I → ℚ}

variable {V : Type} [AddCommGroup V] [Module ℚ V]

def Invariant (F : (I → G) → V) : Prop :=
  ∀ (x : I → G) (v : G), F (fun i => x i * v) = F x

def cube (p q : I → G) (c : ℚ) (F : (I → G) → V) : V :=
  ∑ S ∈ (Finset.univ : Finset I).powerset, ((-1:ℚ)^S.card * c) • F (corner p q S)

theorem restore (ho : Odd (Fintype.card I)) (hu : ∀ i, p i = q i * u)
    {F : (I → G) → V} (h : Invariant F) (c : ℚ) :
    cube p q c F =
      ∑ S ∈ cuts I, ((-1:ℚ)^S.card * c) • F (corner p q S) := by
  let : Nonempty I := Fintype.card_pos_iff.mp (by obtain ⟨k,hk⟩ := ho; omega)
  have he : corner p q ∅ = q := by ext; simp [corner]
  have hf : corner p q Finset.univ = fun i => q i * u := by ext; simp [corner,hu]
  let a := fun S : Finset I => ((-1:ℚ)^S.card * c) • F (corner p q S)
  change ∑ S ∈ (Finset.univ : Finset I).powerset, a S = ∑ S ∈ cuts I, a S
  have hh : a ∅ + a Finset.univ = 0 := by
    simp [a,he,hf,h q u,ho.neg_one_pow]
  rw [cuts,← Finset.add_sum_erase _ a (show ∅ ∈
    (Finset.univ : Finset I).powerset from by simp),← Finset.add_sum_erase _ a
    (show Finset.univ ∈ (Finset.univ : Finset I).powerset.erase ∅ from by
      simp [Finset.univ_nonempty.ne_empty]),← add_assoc,hh,zero_add]

variable [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]

theorem shell (h4 : 4 ≤ Fintype.card I) (hw : Balanced X w)
    (hs : Supported X w) (hc : Separated X) (hne : X.Nonempty)
    (he : X.card = 2 ^ Fintype.card I - 2) :
    Odd (Fintype.card I) ∧ ∃ (a b : I → G) (c : ℚ), ∀ F : (I → G) → V, Invariant F →
      (∑ x ∈ X, w x • F x) = cube a b c F := by
  obtain ⟨r,p,q,u,hu,hp,hr,hi,hx⟩ := rigidity h4 (neighbours hw hs hc) hne hc he
  have hh : ∀ S ∈ cuts I, (w ∘ r) S ≠ 0 :=
    fun S hS => hs _ (by rw [← hx]; exact Finset.mem_image_of_mem r hS)
  obtain ⟨ho,c,hc'⟩ := parity h4 (clean hw hr hx hi) hp (no_square hu) hh
  refine ⟨ho,p,q,c,fun F hF => ?_⟩
  rw [← hx,Finset.sum_image hi,restore ho hp hF]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hw' : w (r S) = (-1:ℚ)^S.card * c := hc' S hS
  obtain ⟨v,hv⟩ := hr S hS
  rw [hw',funext hv,hF _ v]

end

/- The raw alternating cube has all faces zero before normalization. Coning costs at most one term per vertex. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


open WeightProof.Horn
variable {d : ℕ} {w : (Fin (d+2) → G) → ℚ} {Y : Finset (Fin (d+2) → G)}

variable {V : Type} [AddCommGroup V] [Module ℚ V]

omit [Group G] in
theorem cancel_slot (p q : I → G) (c : ℚ) (i : I) (F : (I → G) → V)
    (h : ∀ a b, (∀ j, j ≠ i → a j = b j) → F a = F b) :
    cube p q c F = 0 := by
  let f := fun S : Finset I => ((-1:ℚ)^S.card * c) • F (corner p q S)
  let R := (Finset.univ : Finset I).erase i
  have he : insert i R = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  have hn : i ∉ R := Finset.notMem_erase i _
  change ∑ S ∈ (Finset.univ : Finset I).powerset, f S = 0
  rw [← he,Finset.sum_powerset_insert hn f,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro S hs
  have hi : i ∉ S := fun hi => hn (Finset.mem_powerset.mp hs hi)
  have hh : F (corner p q (insert i S)) = F (corner p q S) :=
    h _ _ (by intro j hj; simp [corner,hj])
  simp [f,hh,Finset.card_insert_of_notMem hi,pow_succ]

theorem raw_cube (p q : Fin (d+2) → G) (c : ℚ) :
    raw (cube p q c liftSheet) = 0 := by
  rw [cube,map_sum]
  simp_rw [map_smul,lift_raw,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  refine cancel_slot p q c i (fun x => (-1:ℚ)^i.val • liftSheet (x ∘ i.succAbove)) ?_
  intro a b h
  have he : a ∘ i.succAbove = b ∘ i.succAbove :=
    funext fun j => h _ (Fin.succAbove_ne i j)
  rw [he]

theorem cube_fill (p q : Fin (d+2) → G) (c : ℚ) :
    ∃ z ∈ Graded G (d+2), bd z = cube p q c (fun x => Slat.N (liftSheet x)) ∧
      z.support.card ≤ 2 ^ (d+2) := by
  have hd : cube p q c liftSheet ∈ Degree G (d+1) :=
    Submodule.sum_mem _ (fun S _ => Submodule.smul_mem _ _ (lift_degree _))
  have he : Slat.N (cube p q c liftSheet) = cube p q c (fun x => Slat.N (liftSheet x)) := by
    simp [cube]
  obtain ⟨z,hz,hb,hs⟩ := fill_of_lift (Nat.succ_pos d) hd (raw_cube _ _ _) he
  refine ⟨z,hz,hb,hs.trans ?_⟩
  let R := (Finset.univ : Finset (Fin (d+2))).powerset
  have hh (S : Finset (Fin (d+2))) (_ : S ∈ R) :
      (((-1:ℚ)^S.card * c) • liftSheet (corner p q S)).support.card ≤ 1 :=
    (Finset.card_le_card (Finsupp.support_smul)).trans (lift_bound _)
  simpa only [R,cube,Finset.card_powerset,Finset.card_univ,Fintype.card_fin,mul_one] using
    sum_bound R _ 1 hh

end

/- The sharp support bound in bi-ordered groups. Equality in at least four positions forces an even degree and a short filling. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


open WeightProof.Horn
variable {d : ℕ} {w : (Fin (d+2) → G) → ℚ} {Y : Finset (Fin (d+2) → G)}
variable [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]

theorem ordered (hd : 2 ≤ d) (hb : Balanced Y w) (hs : Supported Y w)
    (hc : Separated Y) (hne : Y.Nonempty) :
    2 ^ (d+2) - 2 ≤ Y.card ∧
    (Y.card = 2 ^ (d+2) - 2 → Odd (d+2) ∧
    ∃ z ∈ Graded G (d+2), bd z = ∑ x ∈ Y, w x • Slat.N (liftSheet x) ∧
      z.support.card ≤ 2 ^ (d+2)) := by
  refine ⟨by simpa using support_bound (neighbours hb hs hc) hne,fun he => ?_⟩
  have hh : 4 ≤ Fintype.card (Fin (d+2)) := by rw [Fintype.card_fin]; omega
  obtain ⟨ho,p,q,c,hf⟩ := shell (V := Chain G) hh hb hs hc hne (by simpa using he)
  refine ⟨by simpa using ho,?_⟩
  have hi : Invariant (fun x : Fin (d+2) → G => Slat.N (liftSheet x)) := by
    intro x v
    dsimp only
    rw [lift_shift,shift,N_send]
  rw [hf _ hi]
  exact cube_fill _ _ _

theorem strict (hd : 2 ≤ d) (hb : Balanced Y w) (hs : Supported Y w)
    (hc : Separated Y) (hne : Y.Nonempty)
    (hn : (∑ x ∈ Y, w x • Slat.N (liftSheet x)) ∉ Boundary G (d+1)) :
    2 ^ (d+2) - 2 < Y.card := by
  obtain ⟨hl,hh⟩ := ordered hd hb hs hc hne
  refine lt_of_le_of_ne hl fun e => ?_
  obtain ⟨_,z,hz,h,_⟩ := hh e.symm
  exact hn ⟨z,hz,h⟩

end

#print axioms restore
#print axioms shell
#print axioms cancel_slot
#print axioms raw_cube
#print axioms cube_fill
#print axioms ordered
#print axioms strict

end WeightProof.Trades
