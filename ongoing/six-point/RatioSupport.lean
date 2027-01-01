import RatioMoves

/-!
Four positions force a complete row in any narrow support. The resulting bound is independent of the group.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Trades

/- Three projected ratios force a complete row. A missing value at a third position constrains two other rows at once. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}

variable [DecidableEq G] {a b k l : I} {w : (I → G) → ℚ}

def FullAt (X : Finset (I → G)) (j k i : I) (x : I → G) : Prop :=
  ∀ c ∈ values X k j, ∃ z ∈ X, edge i j z = edge i j x ∧ edge k j z = c

omit [Fintype I] [DecidableEq I] in
theorem hit_full (h : Narrow X) (hn : Neighbours X)
    (hkj : k ≠ j) (hik : i ≠ k) (hlk : l ≠ k) (hx : x ∈ X) (hy : y ∈ X)
    (he : edge i j y = edge i j x)
    (he' : ∀ z ∈ X, edge l j z = edge l j x → edge k j z ≠ edge k j y) :
    FullAt X j k i x := by
  obtain ⟨z,hz,v,hv,hh⟩ := hn x hx k
  have hh' := changes hv hh hkj
  have hxz := he' z hz (unchanged hv hlk hkj.symm)
  have hxy := he' x hx rfl
  intro c hc
  rcases three (h k j hkj) (Finset.mem_image_of_mem _ hz) (Finset.mem_image_of_mem _ hx)
      (Finset.mem_image_of_mem _ hy) hh' hxz hxy hc with rfl | rfl | rfl
  · exact ⟨z,hz,unchanged hv hik hkj.symm,rfl⟩
  · exact ⟨x,hx,rfl,rfl⟩
  · exact ⟨y,hy,he,rfl⟩

omit [Group G] in
theorem collision {A : Finset G} {a b c d : G} (h : A.card ≤ 3) (ha : a ∈ A)
    (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (hab : a ≠ b) (hcd : c ≠ d) :
    (c = a ∨ d = a) ∨ (c = b ∨ d = b) := by
  by_cases he : a = c
  · exact .inl (.inl he.symm)
  by_cases hf : b = c
  · exact .inr (.inl hf.symm)
  rcases three h ha hb hc hab he hf hd with e | e | e
  · exact .inl (.inr e)
  · exact .inr (.inr e)
  exact (hcd e.symm).elim

end

/- Four distinct positions suffice for one complete row in any narrow support. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}

variable [DecidableEq G] {a b k l : I} {w : (I → G) → ℚ}

omit [Fintype I] [DecidableEq I] in
theorem full_row (h : Narrow X) (hn : Neighbours X) (hne : X.Nonempty)
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k) :
    ∃ a : I, a ≠ j ∧ a ≠ k ∧ ∃ x ∈ X, FullAt X j k a x := by
  obtain ⟨x,hx⟩ := hne
  by_cases hh : FullAt X j k l x
  · exact ⟨l,hlj,hlk,x,hx,hh⟩
  unfold FullAt at hh
  push Not at hh
  obtain ⟨c,hc,hc'⟩ := hh
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨z,hz,v,hv,h1⟩ := hn x hx i
  obtain ⟨u,hu,t,ht,h2⟩ := hn y hy i
  have he := collision (h i j hij)
    (Finset.mem_image_of_mem _ hz) (Finset.mem_image_of_mem _ hx)
    (Finset.mem_image_of_mem _ hu) (Finset.mem_image_of_mem _ hy)
    (changes hv h1 hij) (changes ht h2 hij)
  have he' : ∃ a ∈ X, ∃ b ∈ X, edge l j a = edge l j x ∧ edge k j b = edge k j y ∧
      edge i j b = edge i j a := by
    have hl : edge l j z = edge l j x := unchanged hv hli hij.symm
    have hk : edge k j u = edge k j y := unchanged ht hik.symm hij.symm
    rcases he with (e | e) | (e | e)
    · exact ⟨z,hz,u,hu,hl,hk,e⟩
    · exact ⟨z,hz,y,hy,hl,rfl,e⟩
    · exact ⟨x,hx,u,hu,rfl,hk,e⟩
    · exact ⟨x,hx,y,hy,rfl,rfl,e⟩
  obtain ⟨a,ha,b,hb,hl,hk,hi⟩ := he'
  refine ⟨i,hij,hik,a,ha,hit_full h hn hkj hik hlk ha hb hi ?_⟩
  intro z hz hs
  rw [hk]
  exact hc' z hz (hs.trans hl)

end

/- An equal-cardinality complete row identifies two ratio sets by a single right translation. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}

variable [DecidableEq G] {a b k l : I} {w : (I → G) → ℚ}

omit [Fintype I] [DecidableEq I] in
theorem transport_row (h : Narrow X) (hik : i ≠ k)
    (hf : FullAt X j k i x) (hb : 3 ≤ (values X k j).card) (hy : y ∈ X) :
    edge k j y * ((edge i j y)⁻¹ * edge i j x) ∈ values X k j := by
  let f : G → G := (· * (edge i j x)⁻¹)
  have he : (values X k j).image f = values X k i := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨z,hz,h1,h2⟩ := hf b hb
      refine Finset.mem_image.mpr ⟨z,hz,?_⟩
      rw [← h2]
      unfold f
      rw [← h1]
      unfold edge
      group
    rw [Finset.card_image_of_injective _ (fun _ _ h => mul_right_cancel h)]
    exact (h _ _ hik.symm).trans hb
  have hh : edge k i y ∈ (values X k j).image f := he.symm ▸ Finset.mem_image_of_mem _ hy
  obtain ⟨a,ha,he'⟩ := Finset.mem_image.mp hh
  have hf' : edge k j y * ((edge i j y)⁻¹ * edge i j x) = a := by
    calc
      _ = edge k i y * edge i j x := by unfold edge; group
      _ = _ := by rw [← he']; exact inv_mul_cancel_right _ _
  rwa [hf']

omit [Fintype I] [DecidableEq I] in
theorem row_group (h : Narrow X) (hn : Neighbours X) (hik : i ≠ k)
    (hij : i ≠ j) (hkj : k ≠ j) (hx : x ∈ X)
    (hf : FullAt X j k i x) (hb : 3 ≤ (values X k j).card) :
    ∃ K : Subgroup G, ThinGroup K ∧ Holds K X i j := by
  have hm : ∀ a ∈ values X i j, Moves (values X k j) (a⁻¹ * edge i j x) := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z,hz,v,hv,hh⟩ := hn y hy k
    refine ⟨_,Finset.mem_image_of_mem _ hz,_,Finset.mem_image_of_mem _ hy,changes hv hh hkj,
      ?_,transport_row h hik hf hb hy⟩
    rw [← show edge i j z = edge i j y from unchanged hv hik hkj.symm]
    exact transport_row h hik hf hb hz
  obtain ⟨K,hK,hs⟩ := few_moves (h _ _ hij) (h _ _ hkj) (Finset.mem_image_of_mem _ hx) hm
  refine ⟨K,hK,fun y hy z hz => ?_⟩
  have hh := K.mul_mem (hs _ (Finset.mem_image_of_mem _ hy))
    (K.inv_mem (hs _ (Finset.mem_image_of_mem _ hz)))
  rwa [mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel_right] at hh

end

/- A pair of positions with a virtually cyclic ratio group exists whenever all ratios take at most three values. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}

variable [DecidableEq G] {a b k l : I} {w : (I → G) → ℚ}

omit [Fintype I] [DecidableEq I] in
theorem two_values (hn : Neighbours X) (hne : X.Nonempty) (hij : i ≠ j)
    (hh : (values X i j).card < 3) : ∃ K : Subgroup G, ThinGroup K ∧ Holds K X i j := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,v,hv,hd⟩ := hn x hx i
  have he := changes hv hd hij
  have ha : ({edge i j y,edge i j x} : Finset G) = values X i j := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_image_of_mem _ hy
      · exact Finset.mem_image_of_mem _ hx
    · simp [he]; omega
  let g := (edge i j y)⁻¹ * edge i j x
  have hb (z) (hz : z ∈ X) : (edge i j z)⁻¹ * edge i j x ∈ Subgroup.zpowers g := by
    have hc : edge i j z ∈ values X i j := Finset.mem_image_of_mem _ hz
    rw [← ha,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with h | h
    · rw [h]; exact Subgroup.mem_zpowers _
    · rw [h,inv_mul_cancel]; exact Subgroup.one_mem _
  refine ⟨_,cyclic_thin g,fun z hz t ht => ?_⟩
  have hm := (Subgroup.zpowers g).mul_mem (hb z hz) ((Subgroup.zpowers g).inv_mem (hb t ht))
  rwa [mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel_right] at hm

omit [DecidableEq I] in
theorem narrow_group (h4 : 4 ≤ Fintype.card I) (hn : Neighbours X) (hne : X.Nonempty)
    (h : Narrow X) : ∃ i j : I, i ≠ j ∧ ∃ K : Subgroup G, ThinGroup K ∧ Holds K X i j := by
  let e := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin 4).le.trans h4) |>.some
  let i := e 0
  let j := e 1
  let k := e 2
  let l := e 3
  have hij : i ≠ j := e.injective.ne (by decide)
  have hkj : k ≠ j := e.injective.ne (by decide)
  by_cases hb : 3 ≤ (values X k j).card
  · obtain ⟨a,haj,hak,x,hx,hf⟩ := full_row h hn hne hij hkj
      (show i ≠ k from e.injective.ne (by decide))
      (show l ≠ i from e.injective.ne (by decide))
      (show l ≠ j from e.injective.ne (by decide))
      (show l ≠ k from e.injective.ne (by decide))
    exact ⟨a,j,haj,row_group h hn hak haj hkj hx hf hb⟩
  exact ⟨k,j,hkj,two_values hn hne hkj (lt_of_not_ge hb)⟩

end

/- In every group, a homogeneous chain of degree at least three killed separately by all faces needs at least a full cube of terms to survive in homology. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


open WeightProof.Horn
variable {d : ℕ} {w : (Fin (d+2) → G) → ℚ} {Y : Finset (Fin (d+2) → G)}
variable {K : Subgroup G} {s t : Fin (d+2)}


theorem wide [DecidableEq G] (hd : 2 ≤ d) (hb : Balanced Y w) (hs : Supported Y w)
    (hc : Separated Y) (hn : total Y w ∉ Boundary G (d+1)) :
    ∃ i j, i ≠ j ∧ 4 ≤ (values Y i j).card := by
  have he : Y.Nonempty := by
    by_contra! hh
    exact hn (by rw [total,hh,Finset.sum_empty]; exact Submodule.zero_mem _)
  have h4 : 4 ≤ Fintype.card (Fin (d+2)) := by rw [Fintype.card_fin]; omega
  by_contra! hh
  have hk : Narrow Y := fun i j hij => Nat.le_of_lt_succ (hh i j hij)
  obtain ⟨i,j,hij,K,hK,hm⟩ := narrow_group h4 (neighbours hb hs hc) he hk
  exact hn (thin_pair (by omega) hm hij hb hK)

theorem universal (hd : 2 ≤ d) (hb : Balanced Y w) (hs : Supported Y w)
    (hc : Separated Y) (hn : total Y w ∉ Boundary G (d+1)) :
    2 ^ (d+2) ≤ Y.card := by
  obtain ⟨i,j,hij,hh⟩ := wide hd hb hs hc hn
  have hl := row_bound (neighbours hb hs hc) hij
  rw [Fintype.card_fin,Nat.add_sub_cancel] at hl
  rw [pow_add,mul_comm]
  exact (Nat.mul_le_mul_right _ hh).trans hl

end

#print axioms hit_full
#print axioms collision
#print axioms full_row
#print axioms transport_row
#print axioms row_group
#print axioms two_values
#print axioms narrow_group
#print axioms wide
#print axioms universal

end WeightProof.Trades
