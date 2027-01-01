import HornAllRanks

/-!
Separating maxima by cuts in a bi-invariant order.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Trades

/- A finite family with a distinct partner after every deletion has a different extremal tuple for every nontrivial cut. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


def Away (i : I) (x y : I → G) (v : G) : Prop := ∀ j, j ≠ i → y j = x j * v

def Neighbours (X : Finset (I → G)) : Prop :=
  ∀ x ∈ X, ∀ i, ∃ y ∈ X, ∃ v, Away i x y v ∧ y i ≠ x i * v

def cuts (I : Type) [Fintype I] [DecidableEq I] : Finset (Finset I) :=
  ((Finset.univ : Finset I).powerset.erase ∅).erase Finset.univ

theorem mem_cuts : S ∈ cuts I ↔ S.Nonempty ∧ ∃ j, j ∉ S := by
  simp only [cuts,Finset.mem_erase,Finset.mem_powerset,Finset.subset_univ,and_true,
    Finset.nonempty_iff_ne_empty]
  rw [and_comm]
  exact and_congr_right (fun _ => by simp [Finset.eq_univ_iff_forall])

theorem cut_size [Nonempty I] : (cuts I).card = 2 ^ Fintype.card I - 2 := by
  rw [cuts,Finset.card_erase_of_mem (by simp [Finset.univ_nonempty.ne_empty]),
    Finset.card_erase_of_mem (by simp),Finset.card_powerset,Finset.card_univ]
  omega

variable [LinearOrder G]

def Before (S : Finset I) (x y : I → G) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, x i * (x j)⁻¹ ≤ y i * (y j)⁻¹

def Peak (X : Finset (I → G)) (S : Finset I) (x : I → G) : Prop :=
  x ∈ X ∧ ∀ y ∈ X, Before S x y → Before S y x

omit [Fintype I] [DecidableEq I] in
theorem peak_in (S : Finset I) {Y : Finset (I → G)} (hs : Y ⊆ X) (hne : Y.Nonempty)
    (hu : ∀ x ∈ Y, ∀ y ∈ X, Before S x y → y ∈ Y) :
    ∃ x ∈ Y, Peak X S x := by
  let down (x : I → G) := X.filter fun z => Before S z x
  obtain ⟨x,hx,he⟩ := Finset.exists_max_image Y (fun x => (down x).card) hne
  refine ⟨x,hx,hs hx,fun y hy h => ?_⟩
  have hc : down x ⊆ down y := by
    intro z hz
    obtain ⟨hz,hh⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz,fun i hi j hj => (hh i hi j hj).trans (h i hi j hj)⟩
  have hd := Finset.eq_of_subset_of_card_le hc (he y (hu _ hx _ hy h))
  have hf : y ∈ down x := by
    rw [hd]
    exact Finset.mem_filter.mpr ⟨hy,fun _ _ _ _ => le_rfl⟩
  exact (Finset.mem_filter.mp hf).2

end

/- The order comparisons across a cut force every off-face neighbour to move in a prescribed direction. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}

variable [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]

omit [Fintype I] [DecidableEq I] [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G] in
theorem unchanged {v : G} {a b : I} (h : Away i x y v) (ha : a ≠ i) (hb : b ≠ i) :
    y a * (y b)⁻¹ = x a * (x b)⁻¹ := by
  rw [h _ ha,h _ hb,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

omit [MulLeftStrictMono G] in
theorem positive {v : G} (h : Peak X S x) (hs : S ∈ cuts I) (hi : i ∈ S)
    (hy : y ∈ X) (he : Away i x y v) : y i ≤ x i * v := by
  by_contra! hh
  have ht (b : I) (hb : b ∉ S) : x i * (x b)⁻¹ < y i * (y b)⁻¹ := by
    have hu := mul_lt_mul_left hh (y b)⁻¹
    rw [he b (fun e => hb (e.symm ▸ hi)),mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at hu
    rw [he b (fun e => hb (e.symm ▸ hi)),mul_inv_rev]
    exact hu
  have hb : Before S x y := by
    intro a ha b hb
    by_cases h : a = i
    · subst a; exact (ht b hb).le
    rw [unchanged (b := b) he h (fun e => hb (e.symm ▸ hi))]
  obtain ⟨b,hb'⟩ := (mem_cuts.mp hs).2
  exact (ht b hb').not_ge (h.2 _ hy hb i hi b hb')

theorem negative {v : G} (h : Peak X S x) (hs : S ∈ cuts I) (hi : i ∉ S)
    (hy : y ∈ X) (he : Away i x y v) : x i * v ≤ y i := by
  by_contra! hh
  have ht (a : I) (ha : a ∈ S) : x a * (x i)⁻¹ < y a * (y i)⁻¹ := by
    have hu := mul_lt_mul_right (inv_lt_inv_iff.mpr hh) (y a)
    rw [he a (fun e => hi (e ▸ ha)),mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at hu
    rw [he a (fun e => hi (e ▸ ha))]
    exact hu
  have hb : Before S x y := by
    intro a ha b hb
    by_cases h : b = i
    · subst b; exact (ht a ha).le
    rw [unchanged he (fun e => hi (e ▸ ha)) h]
  obtain ⟨a,ha⟩ := (mem_cuts.mp hs).1
  exact (ht a ha).not_ge (h.2 _ hy hb a ha i hi)

end

/- At least two to the number of positions minus two distinct terms, with rigidity at equality. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}

variable [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]

theorem unique_colour (h : Neighbours X) (hs : S ∈ cuts I) (ht : T ∈ cuts I)
    (hx : Peak X S x) (hy : Peak X T x) : S = T := by
  ext i
  obtain ⟨y,hY,v,hv,hne⟩ := h x hx.1 i
  constructor
  · intro hi
    by_contra hb
    exact hne (le_antisymm (positive hx hs hi hY hv) (negative hy ht hb hY hv))
  · intro hi
    by_contra hb
    exact hne (le_antisymm (positive hy ht hi hY hv) (negative hx hs hb hY hv))

def Tops (X : Finset (I → G)) (r : Finset I → I → G) : Prop :=
  ∀ S ∈ cuts I, Peak X S (r S)

omit [MulLeftStrictMono G] [MulRightStrictMono G] in
theorem tops_exist (hne : X.Nonempty) : ∃ r, Tops X r := by
  have he (S : Finset I) : ∃ x, Peak X S x := by
    obtain ⟨x,_,hx⟩ := peak_in S (Y := X) (Finset.Subset.refl X) hne
      (fun _ _ _ hy _ => hy)
    exact ⟨x,hx⟩
  choose r hr using he
  exact ⟨r,fun S _ => hr S⟩

theorem distinct (h : Neighbours X) {r : Finset I → I → G} (hr : Tops X r) :
    Set.InjOn r (cuts I : Set (Finset I)) := by
  intro S hs T ht he
  exact unique_colour h hs ht (hr _ hs) (by rw [he]; exact hr _ ht)

theorem support_bound [Nonempty I] (h : Neighbours X) (hne : X.Nonempty) :
    2 ^ Fintype.card I - 2 ≤ X.card := by
  obtain ⟨r,hr⟩ := tops_exist hne
  rw [← cut_size]
  exact Finset.card_le_card_of_injOn r (fun _ hs => (hr _ hs).1) (distinct h hr)

theorem all_peaks [Nonempty I] (h : Neighbours X) (hc : X.card = 2 ^ Fintype.card I - 2)
    {r : Finset I → I → G} (hr : Tops X r) :
    (cuts I).image r = X := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hx
    exact (hr _ hs).1
  rw [Finset.card_image_of_injOn (distinct h hr),cut_size,hc]

end

/- At the minimum support every cross-cut ratio attains its global maximum simultaneously. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}

variable [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]
variable [Nonempty I] {r : Finset I → I → G}

def Across (r : Finset I → I → G) (X : Finset (I → G)) : Prop :=
  ∀ S ∈ cuts I, ∀ i ∈ S, ∀ j ∉ S, ∀ y ∈ X, y i * (y j)⁻¹ ≤ r S i * (r S j)⁻¹

theorem maximal (h : Neighbours X) (hc : X.card = 2 ^ Fintype.card I - 2)
    (hr : Tops X r) : Across r X := by
  intro S hs i hi j hj
  let f (z : I → G) := z i * (z j)⁻¹
  obtain ⟨z,hz,hf⟩ := Finset.exists_max_image X f ⟨_,(hr S hs).1⟩
  let Y := X.filter fun x => f z ≤ f x
  have he : Y.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨hz,le_rfl⟩⟩
  obtain ⟨x,hx,hp⟩ := peak_in S (Y := Y) (Finset.filter_subset _ _) he
    (fun _ hw _ hy hb =>
      Finset.mem_filter.mpr ⟨hy,(Finset.mem_filter.mp hw).2.trans (hb i hi j hj)⟩)
  have hh : x ∈ (cuts I).image r := (all_peaks h hc hr).symm ▸ hp.1
  obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hh
  have eq := unique_colour h hs ht hp (hr _ ht)
  subst T
  exact fun y hy => (hf y hy).trans (Finset.mem_filter.mp hx).2

omit [MulLeftStrictMono G] [MulRightStrictMono G] [Nonempty I] in
theorem agree (hr : Tops X r) (ha : Across r X) (hs : S ∈ cuts I) (ht : T ∈ cuts I)
    (hi : i ∈ S) (hi' : i ∈ T) (hj : j ∉ S) (hj' : j ∉ T) :
    r S i * (r S j)⁻¹ = r T i * (r T j)⁻¹ :=
  le_antisymm (ha _ ht i hi' j hj' _ (hr _ hs).1) (ha _ hs i hi j hj _ (hr _ ht).1)

def maximum (r : Finset I → I → G) (i j : I) := r {i} i * (r {i} j)⁻¹

omit [MulLeftStrictMono G] [MulRightStrictMono G] [Nonempty I] in
theorem peak_ratio (hr : Tops X r) (ha : Across r X) (hs : S ∈ cuts I)
    (hi : i ∈ S) (hj : j ∉ S) : r S i * (r S j)⁻¹ = maximum r i j := by
  have hn : j ∉ ({i} : Finset I) := by
    rw [Finset.mem_singleton]
    exact fun e => hj (e.symm ▸ hi)
  have hh : ({i} : Finset I) ∈ cuts I :=
    mem_cuts.mpr ⟨Finset.singleton_nonempty _,j,hn⟩
  exact agree hr ha hs hh hi (Finset.mem_singleton_self _) hj hn

end

#print axioms mem_cuts
#print axioms cut_size
#print axioms peak_in
#print axioms unchanged
#print axioms positive
#print axioms negative
#print axioms unique_colour
#print axioms tops_exist
#print axioms distinct
#print axioms support_bound
#print axioms all_peaks
#print axioms maximal
#print axioms agree
#print axioms peak_ratio

end WeightProof.Trades
