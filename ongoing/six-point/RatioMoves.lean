import RatioSource

/-!
Three values and one full row give a virtually cyclic subgroup.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Trades

/- Two involutions generate a group with a cyclic subgroup of index at most two. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


theorem cyclic_thin (g : G) : ThinGroup (Subgroup.zpowers g) :=
  ⟨⊤,inferInstance,(Subgroup.topEquiv.isCyclic).mpr (Subgroup.isCyclic_zpowers g)⟩

theorem two_involutions {a b : G} (ha : a*a = 1) (hb : b*b = 1) :
    ThinGroup (Subgroup.closure ({a,b} : Set G)) := by
  let K := Subgroup.closure ({a,b} : Set G)
  let Z := Subgroup.zpowers (a*b)
  have he : a*b ∈ Z := Subgroup.mem_zpowers _
  have hf : b*a ∈ Z := by
    have hu := Z.inv_mem he
    rwa [mul_inv_rev,inv_eq_of_mul_eq_one_left ha,inv_eq_of_mul_eq_one_left hb] at hu
  have hh (g : G) (hg : g ∈ ({a,b} : Set G)) (x : G) (hx : x ∈ Z ∨ a*x ∈ Z) :
      g*x ∈ Z ∨ a*(g*x) ∈ Z := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · rcases hx with h | h
      · right; rwa [← mul_assoc,ha,one_mul]
      exact Or.inl h
    · rcases hx with h | h
      · right; rw [← mul_assoc]; exact Z.mul_mem he h
      left
      have hw := Z.mul_mem hf h
      rwa [mul_assoc,← mul_assoc a,ha,one_mul] at hw
  have h (x : G) (hx : x ∈ K) : x ∈ Z ∨ a*x ∈ Z := by
    refine Subgroup.closure_induction_left (p := fun y _ => y ∈ Z ∨ a*y ∈ Z)
      (Or.inl Z.one_mem) (fun g hg y _ => hh g hg y) ?_ hx
    intro g hg y _ hy
    have hs : g*g = 1 := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact ha
      · exact hb
    rw [inv_eq_of_mul_eq_one_left hs]
    exact hh g hg y hy
  have ha' : a ∈ K := Subgroup.subset_closure (by simp)
  have hb' : b ∈ K := Subgroup.subset_closure (by simp)
  have hl : Z ≤ K := Subgroup.zpowers_le.mpr (K.mul_mem ha' hb')
  let L := Z.subgroupOf K
  refine ⟨L,Subgroup.finiteIndex_iff_finite_quotient.mpr ?_,
    (Subgroup.subgroupOfEquivOfLe hl).isCyclic.mpr (Subgroup.isCyclic_zpowers _)⟩
  let f : Bool → K ⧸ L := fun e => if e then QuotientGroup.mk (⟨a,ha'⟩ : K)
    else QuotientGroup.mk (1 : K)
  apply Finite.of_surjective f
  intro u
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective u
  rcases h x.val x.property with hx | hx
  · refine ⟨false,QuotientGroup.eq.mpr ?_⟩
    rw [inv_one,one_mul]
    exact hx
  · refine ⟨true,QuotientGroup.eq.mpr ?_⟩
    change a⁻¹ * x.val ∈ Z
    rwa [inv_eq_of_mul_eq_one_left ha]

end

/- On a three-element set two moves by a noninvolution occupy a whole three-term progression. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


variable [DecidableEq G] {A B : Finset G} {r s t u : G}

omit [Group G] in
theorem three (h : A.card ≤ 3) (hr : r ∈ A) (hs : s ∈ A) (ht : t ∈ A)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (hu : u ∈ A) :
    u = r ∨ u = s ∨ u = t := by
  have he : ({r,s,t} : Finset G) = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · simpa [hrs,hrt,hst] using h
  rw [← he] at hu
  simpa using hu

def Moves (B : Finset G) (g : G) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x*g ∈ B ∧ y*g ∈ B

theorem consecutive (h : B.card ≤ 3) (hm : Moves B u) (hu : u * u ≠ 1) :
    ∃ b ∈ B, b*u ∈ B ∧ b*u*u ∈ B := by
  obtain ⟨x,hx,y,hy,hxy,h1,h2⟩ := hm
  have hn : ∀ t : G, t ≠ t*u := by
    intro t ht
    have hh := mul_left_cancel (a := t) ((mul_one _).trans ht)
    exact hu (by rw [← hh,one_mul])
  by_cases he : x*u = y
  · exact ⟨x,hx,h1,by rwa [he]⟩
  rcases three h hx hy h1 hxy (hn _) (Ne.symm he) h2 with e | e | e
  · exact ⟨y,hy,h2,by rwa [e]⟩
  · exact (hn y e.symm).elim
  · exact (hxy (mul_right_cancel e.symm)).elim

theorem in_progression (h : B.card ≤ 3) (hm : Moves B u) (hu : u * u ≠ 1)
    (ht : Moves B t) : t ∈ Subgroup.zpowers u := by
  obtain ⟨b,hb,h1,h2⟩ := consecutive h hm hu
  let Z := Subgroup.zpowers u
  have hz : u ∈ Z := Subgroup.mem_zpowers _
  have hn : b ≠ b*u*u := fun he => hu (mul_left_cancel (a := b)
    (by rw [← mul_assoc,← he,mul_one]))
  have hk : b ≠ b*u := fun he => hn (by rw [← he,← he])
  have hg (x) (hx : x ∈ B) : b⁻¹*x ∈ Z := by
    rcases three h hb h1 h2 hk hn (fun he => hk (mul_right_cancel he)) hx with rfl | rfl | rfl
    · rw [inv_mul_cancel]; exact Z.one_mem
    · rw [inv_mul_cancel_left]; exact hz
    · rw [← mul_assoc,inv_mul_cancel_left]; exact Z.mul_mem hz hz
  obtain ⟨x,hx,_,_,_,hx',_⟩ := ht
  have he := Z.mul_mem (Z.inv_mem (hg _ hx)) (hg _ hx')
  rwa [← mul_assoc (b⁻¹),inv_mul_cancel_left] at he

end

/- A complete row and at most three values force a virtually cyclic source group. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


variable [DecidableEq G] {A B : Finset G} {r s t u : G}


theorem three_moves (h : A.card ≤ 3) (hB : B.card ≤ 3) (hr : r ∈ A)
    (hs : s ∈ A) (ht : t ∈ A) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hm : ∀ a ∈ A, Moves B (a⁻¹*r)) :
    ∃ K : Subgroup G, ThinGroup K ∧ ∀ a ∈ A, a⁻¹*r ∈ K := by
  by_cases hh : ∃ a ∈ A, a⁻¹*r*(a⁻¹*r) ≠ 1
  · obtain ⟨a,ha,hu⟩ := hh
    exact ⟨_,cyclic_thin _,fun b hb => in_progression hB (hm a ha) hu (hm b hb)⟩
  push Not at hh
  refine ⟨_,two_involutions (hh _ hs) (hh _ ht),fun a ha => ?_⟩
  rcases three h hr hs ht hrs hrt hst ha with rfl | rfl | rfl
  · rw [inv_mul_cancel]; exact Subgroup.one_mem _
  · exact Subgroup.subset_closure (by simp)
  · exact Subgroup.subset_closure (by simp)

theorem few_moves (h : A.card ≤ 3) (hB : B.card ≤ 3) (hr : r ∈ A)
    (hm : ∀ a ∈ A, Moves B (a⁻¹*r)) :
    ∃ K : Subgroup G, ThinGroup K ∧ ∀ a ∈ A, a⁻¹*r ∈ K := by
  by_cases hs : ∃ s ∈ A, r ≠ s
  · obtain ⟨s,hs,hrs⟩ := hs
    by_cases ht : ∃ t ∈ A, r ≠ t ∧ s ≠ t
    · obtain ⟨t,ht,hrt,hst⟩ := ht
      exact three_moves h hB hr hs ht hrs hrt hst hm
    refine ⟨_,cyclic_thin (s⁻¹*r),fun a ha => ?_⟩
    by_cases he : r = a
    · rw [he,inv_mul_cancel]; exact Subgroup.one_mem _
    have he' : s = a := by by_contra hn; exact ht ⟨a,ha,he,hn⟩
    rw [← he']
    exact Subgroup.mem_zpowers _
  refine ⟨_,cyclic_thin r,fun a ha => ?_⟩
  have he : r = a := by by_contra hn; exact hs ⟨a,ha,hn⟩
  rw [← he,inv_mul_cancel]; exact Subgroup.one_mem _

end

#print axioms cyclic_thin
#print axioms two_involutions
#print axioms three
#print axioms consecutive
#print axioms in_progression
#print axioms three_moves
#print axioms few_moves

end WeightProof.Trades
