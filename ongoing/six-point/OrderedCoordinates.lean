import OrderedPeaks

/-!
At equality the peaks are the nonconstant vertices of a single translated cube.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Trades

/- Four positions suffice to factor the off-diagonal maxima as row factors times inverse column factors. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


variable [LinearOrder G]
variable {r : Finset I → I → G} {a b c o : I}

def coeff (r : Finset I → I → G) (a b : I) := r {a,b} a * (r {a,b} b)⁻¹

theorem along (hr : Tops X r) (ha : Across r X) (hi : c ≠ a) (hj : c ≠ b) :
    coeff r a b = maximum r a c * (maximum r b c)⁻¹ := by
  let S : Finset I := {a,b}
  have h1 : a ∈ S := by simp [S]
  have h2 : b ∈ S := by simp [S]
  have h3 : c ∉ S := by simp [S,hi,hj]
  have hs : S ∈ cuts I := mem_cuts.mpr ⟨⟨a,h1⟩,c,h3⟩
  rw [← peak_ratio hr ha hs h1 h3,← peak_ratio hr ha hs h2 h3]
  rw [mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right]
  rfl

theorem consistency (h4 : 4 ≤ Fintype.card I) (hr : Tops X r) (ha : Across r X)
    (a b c : I) : coeff r a b * coeff r b c = coeff r a c := by
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a,b,c} : Finset I)) (t := Finset.univ) (by
      have := Finset.card_insert_le a ({b,c} : Finset _)
      have := Finset.card_insert_le b ({c} : Finset _)
      simp only [Finset.card_univ,Finset.card_singleton] at *
      omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
  obtain ⟨h1,h2,h3⟩ := hz
  rw [along hr ha h1 h2,along hr ha h2 h3,along hr ha h1 h3]
  group

theorem factor (h4 : 4 ≤ Fintype.card I) (hr : Tops X r) (ha : Across r X) :
    ∃ p q : I → G, ∀ i j, j ≠ i → maximum r i j = p i * (q j)⁻¹ := by
  have hn : ∀ j : I, ∃ i, j ≠ i := by
    intro j
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({j} : Finset I)) (t := Finset.univ) (by simp; omega)
    exact ⟨i,fun he => hi (Finset.mem_singleton.mpr he.symm)⟩
  choose v hv using hn
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  let p := fun i => coeff r i o
  refine ⟨p,fun j => (maximum r (v j) j)⁻¹ * p (v j),fun i j he => ?_⟩
  have hh : coeff r i (v j) * p (v j) = p i := consistency h4 hr ha _ _ _
  rw [← hh,along hr ha he (hv j)]
  group

end

/- At equality the support can be represented by the nonconstant vertices of a single cube. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


variable {r : Finset I → I → G} {p q : I → G}

def corner (p q : I → G) (S : Finset I) (i : I) := if i ∈ S then p i else q i

def Separated (X : Finset (I → G)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ v, (∀ i, y i = x i * v) → x = y

def Charts (r : Finset I → I → G) (p q : I → G) : Prop :=
  ∀ S ∈ cuts I, ∃ v, ∀ i, r S i = corner p q S i * v

theorem coordinates [LinearOrder G] (hr : Tops X r) (ha : Across r X)
    (hpq : ∀ i j, j ≠ i → maximum r i j = p i * (q j)⁻¹) : Charts r p q := by
  intro S hs
  obtain ⟨⟨a,h1⟩,b,h2⟩ := mem_cuts.mp hs
  have he (i j) (hi : i ∈ S) (hj : j ∉ S) : (p i)⁻¹ * r S i = (q j)⁻¹ * r S j := by
    have hh := peak_ratio hr ha hs hi hj
    rw [hpq i j (fun e => hj (e.symm ▸ hi))] at hh
    calc
      _ = (p i)⁻¹ * (r S i * (r S j)⁻¹) * r S j := by group
      _ = _ := by rw [hh]; group
  refine ⟨(p a)⁻¹ * r S a,fun i => ?_⟩
  by_cases hi : i ∈ S
  · rw [corner,ite_eq_left hi,he a b h1 h2,
      ← he i b hi h2,mul_inv_cancel_left]
  · rw [corner,ite_eq_right hi,he a i h1 hi,mul_inv_cancel_left]

theorem jump [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]
    (h4 : 4 ≤ Fintype.card I) (h : Neighbours X) (hc : Separated X)
    (hr : Tops X r) (hv : Charts r p q) (i : I) : p i ≠ q i := by
  intro he
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i} : Finset I)) (t := Finset.univ) (by simp; omega)
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i,j} : Finset I)) (t := Finset.univ) (by
      have := Finset.card_insert_le i ({j} : Finset _)
      simp only [Finset.card_univ,Finset.card_singleton] at *
      omega)
  have hs : ({j} : Finset I) ∈ cuts I := mem_cuts.mpr
    ⟨Finset.singleton_nonempty _,k,fun h => hk (Finset.mem_insert_of_mem h)⟩
  have ht : ({i,j} : Finset I) ∈ cuts I := mem_cuts.mpr ⟨⟨i,by simp⟩,k,hk⟩
  obtain ⟨u,hu⟩ := hv _ hs
  obtain ⟨v,hv⟩ := hv _ ht
  have hh : r {i,j} = r {j} := by
    apply hc _ (hr _ ht).1 _ (hr _ hs).1 (v⁻¹*u)
    intro l
    have hb : corner p q {j} l = corner p q {i,j} l := by
      by_cases hl : l = i
      · subst l; simp [corner,he]
      · simp [corner,hl]
    rw [hu,hv,hb,← mul_assoc,mul_inv_cancel_right]
  have hi := distinct h hr ht hs hh
  have hu' : i ∈ ({j} : Finset I) := hi ▸ (show i ∈ ({i,j} : Finset I) by simp)
  exact hj (Finset.mem_singleton.mpr (Finset.mem_singleton.mp hu').symm)

end

/- A singleton cut must pair with its complementary cut. The right quotients are therefore constant in all positions. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


variable {r : Finset I → I → G} {p q : I → G}

theorem partner (hne : ∀ i, p i ≠ q i)
    (ht : T ∈ cuts I) {v : G}
    (h : Away i (corner p q {i}) (corner p q T) v)
    (hh : corner p q T i ≠ corner p q {i} i * v) :
    ∀ j, j ≠ i → p j = q j * v := by
  intro j hj
  have hn := h j hj
  by_cases he : j ∈ T
  · simpa [corner,he,hj] using hn
  have hv : q j = q j * v := by simpa [corner,hj,he] using hn
  have hw : v = 1 := mul_left_cancel (a := q j) (hv.symm.trans (mul_one _).symm)
  subst v
  obtain ⟨k,hk⟩ := (mem_cuts.mp ht).1
  by_cases hki : k = i
  · subst k
    simp [corner,hk] at hh
  exact (hne k (by simpa [corner,hk,hki] using h k hki)).elim

theorem single_shift (h4 : 4 ≤ Fintype.card I) (h : Neighbours X)
    (hX : (cuts I).image r = X) (hr : Charts r p q) (hne : ∀ i, p i ≠ q i)
    (i : I) : ∃ v, ∀ j, j ≠ i → p j = q j * v := by
  obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i} : Finset I)) (t := Finset.univ) (by simp; omega)
  have hs : ({i} : Finset I) ∈ cuts I := mem_cuts.mpr ⟨Finset.singleton_nonempty _,l,hl⟩
  have hx : r {i} ∈ X := by rw [← hX]; exact Finset.mem_image_of_mem r hs
  obtain ⟨y,hy,v,hv,hh⟩ := h _ hx i
  rw [← hX] at hy
  obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨u,hu⟩ := hr _ hs
  obtain ⟨w,hw⟩ := hr _ ht
  refine ⟨u * v * w⁻¹,partner hne ht (i := i) ?_ ?_⟩
  · intro j hj
    have hc := hv j hj
    rw [hu,hw] at hc
    exact (eq_mul_inv_iff_mul_eq.mpr (by rw [hc,mul_assoc])).trans (mul_assoc _ _ _)
  · intro he
    apply hh
    rw [hu,hw,he]
    group

theorem one_shift (h4 : 4 ≤ Fintype.card I)
    (h : ∀ i, ∃ v, ∀ j, j ≠ i → p j = q j * v) :
    ∃ v, ∀ i, p i = q i * v := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  refine ⟨(q a)⁻¹ * p a,fun i => ?_⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a,i} : Finset I)) (t := Finset.univ) (by
      have := Finset.card_insert_le a ({i} : Finset _)
      simp only [Finset.card_univ,Finset.card_singleton] at *
      omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
  obtain ⟨v,hv⟩ := h j
  rw [hv i (Ne.symm hj.2),hv a (Ne.symm hj.1),inv_mul_cancel_left]

end

/- Rigidity at the support bound, and the neighbour condition from separate vanishing of the faces. -/
section
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    {X : Finset (I → G)} {x y : I → G} {S T : Finset I} {i j : I}


def Balanced (X : Finset (I → G)) (w : (I → G) → ℚ) : Prop :=
  ∀ (i : I) (y : I → G), (∑ x ∈ X, if ∃ v, Away i y x v then w x else 0) = 0

def Supported (X : Finset (I → G)) (w : (I → G) → ℚ) : Prop :=
  ∀ x ∈ X, w x ≠ 0

omit [Fintype I] in
theorem neighbours {w : (I → G) → ℚ} (h : Balanced X w)
    (hs : Supported X w) (hc : Separated X) : Neighbours X := by
  intro x hx i
  by_contra! hne
  have hh := h i x
  rw [Finset.sum_eq_single_of_mem x hx] at hh
  · have he : ∃ v, Away i x x v := ⟨1,by intro j _; simp⟩
    rw [ite_eq_left he] at hh
    exact hs x hx hh
  · intro y hy he
    apply ite_eq_right
    rintro ⟨v,hv⟩
    apply he
    symm
    apply hc x hx y hy v
    intro j
    by_cases hj : j = i
    · subst j
      exact hne _ hy v hv
    exact hv j hj

variable [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]

theorem rigidity (h4 : 4 ≤ Fintype.card I) (h : Neighbours X) (hne : X.Nonempty)
    (hs : Separated X) (hc : X.card = 2 ^ Fintype.card I - 2) :
    ∃ (r : Finset I → I → G) (p q : I → G) (u : G), u ≠ 1 ∧
      (∀ i, p i = q i * u) ∧ Charts r p q ∧ Set.InjOn r (cuts I : Set (Finset I)) ∧
      (cuts I).image r = X := by
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r,hr⟩ := tops_exist hne
  have he := all_peaks h hc hr
  have ha := maximal h hc hr
  obtain ⟨p,q,hpq⟩ := factor h4 hr ha
  have hv := coordinates hr ha hpq
  have hj := jump h4 h hs hr hv
  obtain ⟨u,hu⟩ := one_shift h4 (single_shift h4 h (by ext y; rw [← he]; simp) hv hj)
  refine ⟨r,p,q,u,?_,hu,hv,distinct h hr,he⟩
  rintro rfl
  obtain ⟨i⟩ := ‹Nonempty I›
  exact hj i (by simpa using hu i)

end

#print axioms along
#print axioms consistency
#print axioms factor
#print axioms coordinates
#print axioms jump
#print axioms partner
#print axioms single_shift
#print axioms one_shift
#print axioms neighbours
#print axioms rigidity

end WeightProof.Trades
