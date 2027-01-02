import OrderedCoordinates
import HornCover
import AnchorVirtual

/-!
Any two positions give a subgroup source without increasing support. No order is assumed.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Trades

/- The size of a fibre with a fixed set of ratios is at least exponential in the number of free positions. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}

variable [DecidableEq G] {a b k l : I} {w : (I → G) → ℚ}

def edge (i j : I) (x : I → G) : G := x i * (x j)⁻¹

def values (X : Finset (I → G)) (i j : I) : Finset G :=
  X.image (edge i j)

omit [Fintype I] [DecidableEq I] [DecidableEq G] in
theorem changes {v : G} (h : Away i x y v) (hi : y i ≠ x i * v) (hj : i ≠ j) :
    edge i j y ≠ edge i j x := by
  intro he
  rw [edge,edge,h j hj.symm,mul_inv_rev,← mul_assoc] at he
  exact hi (mul_inv_eq_iff_eq_mul.mp (mul_right_cancel he))

def CanChange (X : Finset (I → G)) (S : Finset I) : Prop :=
  ∀ x ∈ X, ∀ i ∈ S, ∃ y ∈ X, ∃ v, Away i x y v ∧ y i ≠ x i * v

omit [Fintype I] [DecidableEq G] in
theorem split_at (h : CanChange X (insert i S)) (hi : i ∉ S) (hj : j ∉ S)
    (p : G → Prop) [DecidablePred p] :
    CanChange (X.filter (fun x => p (edge i j x))) S := by
  intro x hx a ha
  obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
  obtain ⟨y,hy,v,hv,hh⟩ := h x hx a (Finset.mem_insert_of_mem ha)
  have he : edge i j y = edge i j x := unchanged hv
    (fun e => hi (e.symm ▸ ha)) (fun e => hj (e.symm ▸ ha))
  exact ⟨y,Finset.mem_filter.mpr ⟨hy,he.symm ▸ hp⟩,v,hv,hh⟩

omit [Fintype I] in
theorem many (h : CanChange X S) (hne : X.Nonempty) (hj : j ∉ S) :
    2 ^ S.card ≤ X.card := by
  induction S using Finset.induction_on generalizing X with
  | empty => simpa using Finset.card_pos.mpr hne
  | @insert i S hi ih =>
    simp only [Finset.mem_insert,not_or] at hj
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy,v,hv,hd⟩ := h x hx i (Finset.mem_insert_self _ _)
    have hn := changes hv hd (Ne.symm hj.1)
    let p : (I → G) → Prop := fun z => edge i j z = edge i j x
    have h1 := ih (X := X.filter p) (split_at h hi hj.2 (· = edge i j x))
      ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩ hj.2
    have h2 := ih (X := X.filter (fun z => ¬ p z)) (split_at h hi hj.2 (· ≠ edge i j x))
      ⟨y,Finset.mem_filter.mpr ⟨hy,hn⟩⟩ hj.2
    rw [Finset.card_insert_of_notMem hi,pow_succ,mul_two,← Finset.card_filter_add_card_filter_not (s := X) p]
    exact Nat.add_le_add h1 h2

end

/- A support below the full cube has at most three values of every ratio. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}

variable [DecidableEq G] {a b k l : I} {w : (I → G) → ℚ}

theorem row_bound (h : Neighbours X) (hij : i ≠ j) :
    (values X i j).card * 2 ^ (Fintype.card I - 2) ≤ X.card := by
  let S := (Finset.univ.erase j).erase i
  have he : S.card = Fintype.card I - 2 := by
    rw [Finset.card_erase_of_mem (by simp [hij]),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega
  have hs : CanChange X (insert i S) := fun x hx a _ => h x hx a
  have hj : j ∉ S := by simp [S]
  have hi : i ∉ S := Finset.notMem_erase i _
  have hm : Set.MapsTo (edge i j) (X : Set (I → G)) (values X i j : Set G) :=
    fun x hx => Finset.mem_image_of_mem _ hx
  rw [Finset.card_eq_sum_card_fiberwise hm,← he,← Nat.nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun t ht => ?_
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  exact many (split_at hs hi hj (· = edge i j x)) ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩ hj

def Narrow (X : Finset (I → G)) : Prop :=
  ∀ i j, i ≠ j → (values X i j).card ≤ 3

theorem narrow (h : Neighbours X) (h4 : 4 ≤ Fintype.card I)
    (hc : X.card < 2 ^ Fintype.card I) : Narrow X := by
  intro i j hij
  by_contra! hh
  have hl := row_bound h hij
  have he : 4 * 2 ^ (Fintype.card I - 2) = 2 ^ Fintype.card I := by
    calc
      _ = 2 ^ 2 * 2 ^ (Fintype.card I - 2) := rfl
      _ = _ := by rw [← pow_add,Nat.add_sub_cancel' (by omega)]
  exact hc.not_ge (he ▸ (Nat.mul_le_mul_right _ (show 4 ≤ _ from hh)).trans hl)

end

/- Balanced rows annihilate any vector-valued expression constant after the relevant deletion. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


variable {w : (I → G) → ℚ}

def label (i : I) (x : I → G) : Set (I → G) :=
  {y | ∃ v, Away i x y v}

omit [Fintype I] [DecidableEq I] in
theorem label_iff : label i x = label i y ↔ ∃ v, Away i x y v := by
  constructor
  · intro h
    change y ∈ label i x
    rw [h]
    exact ⟨1,by intro j _; simp⟩
  rintro ⟨u,hu⟩
  ext z
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨u⁻¹*v,fun j hj => by rw [hv j hj,hu j hj,← mul_assoc,mul_inv_cancel_right]⟩
  · rintro ⟨v,hv⟩
    exact ⟨u*v,fun j hj => by rw [hv j hj,hu j hj,mul_assoc]⟩

omit [Fintype I] [DecidableEq I] in
theorem zero_on {V : Type} [AddCommGroup V] [Module ℚ V] (hb : Balanced X w)
    (i : I) (F : (I → G) → V)
    (h : ∀ x ∈ X, ∀ y ∈ X, ∀ v, Away i x y v → F x = F y) :
    (∑ x ∈ X, w x • F x) = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (show ∀ x ∈ X, label i x ∈ X.image (label i) from fun _ hx => Finset.mem_image_of_mem _ hx)]
  apply Finset.sum_eq_zero
  intro l hl
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hl
  have he : (∑ x ∈ X with label i x = label i y, w x) = 0 := by
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl ?_) (hb i y)
    intro x _
    simp only [eq_comm (a := label i x),label_iff]
  calc
    _ = ∑ x ∈ X with label i x = label i y, w x • F y := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hx,hh⟩ := Finset.mem_filter.mp hx
      obtain ⟨v,hv⟩ := label_iff.mp hh
      rw [h x hx y hy v hv]
    _ = _ := by rw [← Finset.sum_smul,he,zero_smul]

end

/- After rebasing at j, the only nontrivial shifts arise from ratios of entries in one other position. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


def Holds (K : Subgroup G) (X : Finset (I → G)) (i j : I) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, (edge i j x)⁻¹ * edge i j y ∈ K

def baseAt (j : I) (x : I → G) : I → G := fun k => edge k j x

omit [Fintype I] [DecidableEq I] in
theorem shifts {K : Subgroup G} (h : Holds K X i j) (hij : i ≠ j) (hx : x ∈ X)
    (hy : y ∈ X) {a : I} {v : G} (hv : Away a x y v) :
    ∃ t ∈ K, Away a (baseAt j x) (baseAt j y) t := by
  by_cases ha : j = a
  · subst a
    refine ⟨(edge i j x)⁻¹ * edge i j y,h x hx y hy,fun k hk => ?_⟩
    simp only [baseAt,edge,hv i hij,hv k hk]
    group
  · refine ⟨1,K.one_mem,fun k hk => ?_⟩
    rw [mul_one]
    exact unchanged hv hk ha

open WeightProof.Horn
variable {d : ℕ} {w : (Fin (d+2) → G) → ℚ} {Y : Finset (Fin (d+2) → G)}

variable {K : Subgroup G} {s t : Fin (d+2)}

def rebased (j : Fin (d+2)) (Y : Finset (Fin (d+2) → G)) (w : (Fin (d+2) → G) → ℚ) :=
  ∑ x ∈ Y, w x • liftSheet (baseAt j x)

theorem rebase_rel (h : Holds K Y s t) (hst : s ≠ t) (hb : Balanced Y w) :
    raw (rebased t Y w) ∈ rel (K : Set G) := by
  let L := rel (K : Set G)
  rw [rebased,map_sum]
  simp_rw [map_smul,lift_raw,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Submodule.sum_mem _ fun a _ => ?_
  change _ ∈ L
  rw [← Submodule.Quotient.mk_eq_zero]
  let f := fun x : Fin (d+2) → G => (-1:ℚ)^a.val • liftSheet (baseAt t x ∘ a.succAbove)
  change L.mkQ (∑ x ∈ Y, w x • f x) = 0
  rw [map_sum]
  simp_rw [map_smul]
  apply zero_on hb a (fun x => L.mkQ (f x))
  intro x hx y hy v hv
  obtain ⟨u,hu,he⟩ := shifts h hst hx hy hv
  have hc : baseAt t y ∘ a.succAbove = fun j => (baseAt t x ∘ a.succAbove) j * u :=
    funext fun j => he _ (Fin.succAbove_ne a j)
  dsimp only [f]
  rw [hc,lift_shift,map_smul,map_smul]
  have hm : L.mkQ (shift u (liftSheet (baseAt t x ∘ a.succAbove)) -
      liftSheet (baseAt t x ∘ a.succAbove)) = 0 :=
    (Submodule.Quotient.mk_eq_zero L).mpr (difference hu _)
  rw [map_sub,sub_eq_zero] at hm
  rw [hm]

end

/- Each individual pair of positions provides a subgroup source without increasing the support. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


open WeightProof.Horn
variable {d : ℕ} {w : (Fin (d+2) → G) → ℚ} {Y : Finset (Fin (d+2) → G)}
variable {K : Subgroup G} {s t : Fin (d+2)}


def total (Y : Finset (Fin (d+2) → G)) (w : (Fin (d+2) → G) → ℚ) : Chain G :=
  ∑ x ∈ Y, w x • Slat.N (liftSheet x)

theorem any_pair (h : Holds K Y s t) (hst : s ≠ t) (hb : Balanced Y w) :
    ComesFrom K (d+1) (total Y w) Y.card := by
  have hd : rebased t Y w ∈ Degree G (d+1) :=
    Submodule.sum_mem _ (fun _ _ => Submodule.smul_mem _ _ (lift_degree _))
  have he : Slat.N (rebased t Y w) = total Y w := by
    rw [rebased,total,map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hb' : baseAt t x = fun j => x j * (x t)⁻¹ := rfl
    rw [map_smul,hb',lift_shift,shift,N_send]
  obtain ⟨z,hz,hm,hc⟩ := from_subgroup hd (rebase_rel h hst hb)
  rw [he] at hm
  refine ⟨z,hz,hm,hc.trans ?_⟩
  have hh (x : Fin (d+2) → G) (_ : x ∈ Y) :
      (w x • liftSheet (baseAt t x)).support.card ≤ 1 :=
    (Finset.card_le_card Finsupp.support_smul).trans (lift_bound _)
  simpa only [rebased,mul_one] using sum_bound Y _ 1 hh

def ThinGroup (G : Type) [Group G] : Prop :=
  ∃ L : Subgroup G, L.FiniteIndex ∧ IsCyclic L

theorem thin_zero (h : ThinGroup G) (hd : 1 ≤ d) {x : Chain G} (hx : x ∈ Cycle G (d+1)) :
    x ∈ Boundary G (d+1) := by
  obtain ⟨L,hL,hc⟩ := h
  obtain ⟨z,hz,he,_⟩ := transfer_origin L hx
  have ha : z ∈ Boundary L (d+1) := by
    cases finite_or_infinite L with
    | inl hf =>
      let := Fintype.ofFinite L
      obtain ⟨y,hy,hy',_⟩ := fill_finite (Nat.succ_pos d) hz
      exact ⟨y,hy,hy'⟩
    | inr hi =>
      let : IsFreeGroup L := IsFreeGroup.ofMulEquiv
        ((FreeGroup.mulEquivIntOfUnique (α := Unit)).trans (intCyclicMulEquiv (G := L)))
      exact free_vanishing (by omega) hz
  have hh := (Boundary G (d+1)).add_mem he (push_boundary L.subtype ha)
  rwa [sub_add_cancel] at hh

theorem thin_pair (hd : 1 ≤ d) (h : Holds K Y s t) (hst : s ≠ t)
    (hb : Balanced Y w) (hk : ThinGroup K) : total Y w ∈ Boundary G (d+1) := by
  by_contra hn
  obtain ⟨z,hz,hz',_⟩ := obstruction_in_subgroup (any_pair h hst hb) hn
  exact hz' (thin_zero hk hd hz)

end

#print axioms changes
#print axioms split_at
#print axioms many
#print axioms row_bound
#print axioms narrow
#print axioms label_iff
#print axioms zero_on
#print axioms shifts
#print axioms rebase_rel
#print axioms any_pair
#print axioms thin_zero
#print axioms thin_pair

end WeightProof.Trades
