module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card

/-!
Product ranks by separating a family of rank-one linear maps.
The domain and codomain may have different dimensions.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.ProductRanks

open Finset Module
open scoped BigOperators

variable {k U V : Type} [Field k]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

abbrev Maps (k U V : Type) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] := V →ₗ[k] U

variable {S T : Submodule k (Maps k U V)} {f g : Maps k U V}

section Lattice

omit [FiniteDimensional k U] [FiniteDimensional k V]

def output (S : Submodule k (Maps k U V)) : Submodule k U :=
  ⨆ f : S, LinearMap.range f.val

def vanish (S : Submodule k (Maps k U V)) : Submodule k V where
  carrier := {x | ∀ f ∈ S, f x = 0}
  add_mem' := by
    intro x y h j f hf
    rw [map_add, h f hf, j f hf, add_zero]
  zero_mem' := by
    intro f _
    exact map_zero f
  smul_mem' := by
    intro a x h f hf
    rw [map_smul, h f hf, smul_zero]

theorem range_le (hf : f ∈ S) : LinearMap.range f ≤ output S :=
  le_iSup (fun g : S => LinearMap.range g.val) ⟨f,hf⟩

theorem mem_output (hf : f ∈ S) (x : V) : f x ∈ output S :=
  range_le hf ⟨x,rfl⟩

theorem vanish_le (hf : f ∈ S) : vanish S ≤ LinearMap.ker f :=
  fun _ hx => LinearMap.mem_ker.mpr (hx f hf)

theorem output_mono (h : S ≤ T) : output S ≤ output T :=
  iSup_le fun f => range_le (h f.property)

theorem output_sup (S T : Submodule k (Maps k U V)) :
    output (S ⊔ T) = output S ⊔ output T := by
  refine le_antisymm ?_ (sup_le (output_mono le_sup_left) (output_mono le_sup_right))
  apply iSup_le
  intro f y hy
  obtain ⟨x,rfl⟩ := hy
  obtain ⟨p,hp,q,hq,h⟩ := Submodule.mem_sup.mp f.property
  change f.val x ∈ _
  rw [← h,LinearMap.add_apply]
  exact Submodule.mem_sup.mpr ⟨_,mem_output hp x,_,mem_output hq x,rfl⟩

theorem vanish_sup (S T : Submodule k (Maps k U V)) :
    vanish (S ⊔ T) = vanish S ⊓ vanish T := by
  ext x
  constructor
  · intro hx
    exact ⟨fun f hf => hx f (Submodule.mem_sup_left hf),
           fun f hf => hx f (Submodule.mem_sup_right hf)⟩
  · intro hx f hf
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hf
    rw [LinearMap.add_apply,hx.1 _ hp,hx.2 _ hq,add_zero]

end Lattice

def size (S : Submodule k (Maps k U V)) : ℕ :=
  finrank k (output S) + finrank k V - finrank k (vanish S)

def rk (f : Maps k U V) : ℕ := finrank k (LinearMap.range f)

/-- A sum of two maps loses rank only where their images overlap or
their kernels fail to span the domain. -/
theorem sum_rank (hf : f ∈ S) (hg : g ∈ T) :
    size (S ⊔ T) + rk f + rk g ≤ size S + size T + rk (f + g) := by
  let D := LinearMap.ker (f+g)
  let a := f.comp D.subtype
  have ha : LinearMap.range a ≤ output S ⊓ output T := by
    rintro y ⟨x,rfl⟩
    have e : f x.val + g x.val = 0 := LinearMap.mem_ker.mp x.property
    change f x.val ∈ _
    refine ⟨mem_output hf x.val,?_⟩
    rw [eq_neg_of_add_eq_zero_left e]
    exact (output T).neg_mem (mem_output hg x.val)
  have he : (LinearMap.ker a).map D.subtype ≤ LinearMap.ker f ⊓ LinearMap.ker g := by
    rintro y ⟨x,hx,rfl⟩
    have e : f x.val + g x.val = 0 := LinearMap.mem_ker.mp x.property
    have u : f x.val = 0 := LinearMap.mem_ker.mp hx
    rw [u,zero_add] at e
    exact ⟨LinearMap.mem_ker.mpr u,LinearMap.mem_ker.mpr e⟩
  have hr := Submodule.finrank_mono ha
  have hk := Submodule.finrank_mono he
  rw [Submodule.finrank_map_subtype_eq] at hk
  have e := LinearMap.finrank_range_add_finrank_ker a
  have hD : finrank k (LinearMap.ker (f+g)) ≤
      finrank k (output S ⊓ output T : Submodule k U) +
      finrank k (LinearMap.ker f ⊓ LinearMap.ker g : Submodule k V) := by
    change finrank k D ≤ _
    exact e ▸ Nat.add_le_add hr hk
  have hlo := Submodule.finrank_mono (sup_le_sup (vanish_le hf) (vanish_le hg))
  have o := Submodule.finrank_sup_add_finrank_inf_eq (output S) (output T)
  have v := Submodule.finrank_sup_add_finrank_inf_eq (vanish S) (vanish T)
  have j := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker f) (LinearMap.ker g)
  have m := Submodule.finrank_le (vanish S)
  have n := Submodule.finrank_le (vanish T)
  have p := LinearMap.finrank_range_add_finrank_ker f
  have q := LinearMap.finrank_range_add_finrank_ker g
  have r := LinearMap.finrank_range_add_finrank_ker (f+g)
  have bal (X : Submodule k (Maps k U V)) :
      size X + finrank k (vanish X) = finrank k (output X) + finrank k V := by
    exact Nat.sub_add_cancel ((Submodule.finrank_le (vanish X)).trans (Nat.le_add_left _ _))
  have b1 := bal S
  have b2 := bal T
  have b3 := bal (S ⊔ T)
  rw [output_sup,vanish_sup] at b3
  unfold rk
  omega

omit [FiniteDimensional k U] in
theorem positive (hf : f ≠ 0) : 0 < rk f := by
  unfold rk
  exact Nat.pos_of_ne_zero fun eq =>
    hf (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp eq))

variable {ι : Type} {x : ι → Maps k U V} {I A B : Finset ι}

section Split

omit [FiniteDimensional k U] [FiniteDimensional k V]

/-- Linear span of a family indexed by a finite set. -/
def gen (x : ι → Maps k U V) (I : Finset ι) : Submodule k (Maps k U V) :=
  Submodule.span k (x '' (I : Set ι))

theorem mem_gen {i : ι} (hi : i ∈ I) : x i ∈ gen x I :=
  Submodule.subset_span ⟨i,hi,rfl⟩

theorem gen_empty (x : ι → Maps k U V) : gen x ∅ = ⊥ := by simp [gen]

theorem gen_one (x : ι → Maps k U V) (i : ι) :
    gen x {i} = Submodule.span k {x i} := by simp [gen]

variable [DecidableEq ι]

theorem gen_union (x : ι → Maps k U V) (A B : Finset ι) :
    gen x (A ∪ B) = gen x A ⊔ gen x B := by
  simp only [gen, coe_union, Set.image_union, Submodule.span_union]

def Split (x : ι → Maps k U V) (I : Finset ι) : Prop :=
  ∃ A B, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = I ∧ Disjoint (gen x A) (gen x B)

/-- A vector separates a family when it has a nonzero component on each
nonempty direct summand supported by a subset. -/
def Separates (x : ι → Maps k U V) (I : Finset ι) (f : Maps k U V) : Prop :=
  f ∈ gen x I ∧
  ∀ C D, C ∪ D = I → Disjoint (gen x C) (gen x D) → f ∈ gen x C → D = ∅

theorem Separates.ne (h : Separates x I f) (hn : I.Nonempty) : f ≠ 0 := by
  rintro rfl
  have he := h.2 ∅ I (empty_union _) (by rw [gen_empty]; exact disjoint_bot_left)
    (Submodule.zero_mem _)
  exact hn.ne_empty he

omit [DecidableEq ι] in
theorem disjoint_summand {X Y Z : Submodule k (Maps k U V)}
    (h : Disjoint (X ⊔ Y) Z) (j : Disjoint X Y) : Disjoint (X ⊔ Z) Y := by
  rw [Submodule.disjoint_def] at *
  intro v hv hy
  obtain ⟨u,hu,w,hw,e⟩ := Submodule.mem_sup.mp hv
  have t : w ∈ X ⊔ Y := by
    have d : v - u = w := by rw [← e,add_sub_cancel_left]
    rw [← d]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right hy) (Submodule.mem_sup_left hu)
  have z := h w t hw
  rw [z,add_zero] at e
  exact j v (e ▸ hu) hy

theorem Separates.proj (h : Separates x I (f+g)) (ha : f ∈ gen x A) (hb : g ∈ gen x B)
    (hu : A ∪ B = I) (hd : Disjoint (gen x A) (gen x B)) :
    Separates x A f := by
  refine ⟨ha,?_⟩
  intro C D hc hj hf
  subst A
  rw [gen_union] at hd
  refine h.2 (C ∪ B) D ?_ ?_ ?_
  · rw [← hu, union_right_comm]
  · rw [gen_union]
    exact disjoint_summand hd hj
  · rw [gen_union]
    exact Submodule.mem_sup.mpr ⟨_,hf,_,hb,rfl⟩

theorem separates_of_connected (c : ¬ Split x I) (hm : f ∈ gen x I)
    (hn : f ≠ 0) : Separates x I f := by
  refine ⟨hm,?_⟩
  intro A B hu hd hf
  by_contra hb
  have ha : A.Nonempty := by
    by_contra! h
    rw [h,gen_empty,Submodule.mem_bot] at hf
    exact hn hf
  exact c ⟨A,B,ha,nonempty_iff_ne_empty.mpr hb,hu,hd⟩

theorem separates_erase (c : ¬ Split x I) {i : ι} (hi : i ∈ I)
    (h : (I.erase i).Nonempty) : Separates x (I.erase i) (x i) := by
  have hu : I.erase i ∪ {i} = I := by rw [union_singleton,insert_erase hi]
  constructor
  · by_contra hn
    refine c ⟨I.erase i,{i},h,singleton_nonempty _,hu,?_⟩
    rw [gen_one]
    exact Submodule.disjoint_span_singleton_of_notMem hn
  · intro C D hC hd hm
    by_contra hn
    refine c ⟨C ∪ {i},D,⟨i,mem_union_right _ (mem_singleton_self _)⟩,
      nonempty_iff_ne_empty.mpr hn,?_,?_⟩
    · rw [union_right_comm,hC,hu]
    · rw [gen_union,gen_one,sup_eq_left.mpr
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm))]
      exact hd

end Split

omit [FiniteDimensional k U] [FiniteDimensional k V] in
theorem output_one (x : ι → Maps k U V) (i : ι) :
    output (gen x {i}) = LinearMap.range (x i) := by
  refine le_antisymm ?_ (range_le (mem_gen (mem_singleton_self _)))
  apply iSup_le
  intro f y hy
  obtain ⟨v,rfl⟩ := hy
  obtain ⟨f,hf⟩ := f
  rw [gen_one,Submodule.mem_span_singleton] at hf
  obtain ⟨c,hc⟩ := hf
  change f v ∈ _
  rw [← hc, LinearMap.smul_apply]
  exact ⟨c • v,map_smul _ _ _⟩

omit [FiniteDimensional k U] [FiniteDimensional k V] in
theorem vanish_one (x : ι → Maps k U V) (i : ι) :
    vanish (gen x {i}) = LinearMap.ker (x i) := by
  refine le_antisymm (vanish_le (mem_gen (mem_singleton_self _))) ?_
  intro v hv f hf
  rw [gen_one,Submodule.mem_span_singleton] at hf
  obtain ⟨c,rfl⟩ := hf
  rw [LinearMap.smul_apply,LinearMap.mem_ker.mp hv,smul_zero]

omit [FiniteDimensional k U] in
theorem size_one (x : ι → Maps k U V) (i : ι) :
    size (gen x {i}) = 2 * rk (x i) := by
  rw [size,rk,output_one,vanish_one]
  have e := LinearMap.finrank_range_add_finrank_ker (x i)
  omega

omit [FiniteDimensional k U] [FiniteDimensional k V] in
theorem nonzero_rank_one (hf : rk f = 1) : f ≠ 0 := by
  rintro rfl
  rw [rk,LinearMap.range_eq_bot.mpr rfl,finrank_bot] at hf
  omega

variable [DecidableEq ι]

omit [FiniteDimensional k U] [FiniteDimensional k V] in
theorem sides_lt (r : ∀ i ∈ I, rk (x i) = 1)
    (hu : A ∪ B = I) (hd : Disjoint (gen x A) (gen x B)) (h : B.Nonempty) :
    A ⊂ I := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨by rw [← hu]; exact subset_union_left, ?_⟩
  intro e
  obtain ⟨i,hi⟩ := h
  have hI : i ∈ I := hu ▸ mem_union_right A hi
  have hA : i ∈ A := e.symm ▸ hI
  exact nonzero_rank_one (r i hI) (Submodule.disjoint_def.mp hd (x i)
    (mem_gen hA) (mem_gen hi))

/-- The induction does not require the separating vector to have rank one. -/
theorem rank_separating (I : Finset ι) (hI : I.Nonempty)
    (r : ∀ i ∈ I, rk (x i) = 1) (f : Maps k U V) (s : Separates x I f) :
    size (gen x I) ≤ finrank k (gen x I) + rk f := by
  induction I using Finset.strongInductionOn generalizing f with
  | _ I ih =>
    have pos := positive (s.ne hI)
    by_cases h : Split x I
    · obtain ⟨A,B,hA,hB,hu,hd⟩ := h
      have ha := sides_lt r hu hd hB
      have hb := sides_lt r ((union_comm B A).trans hu) hd.symm hA
      have hgen : gen x I = gen x A ⊔ gen x B := hu ▸ gen_union x A B
      obtain ⟨a,ma,b,mb,e⟩ := Submodule.mem_sup.mp (hgen ▸ s.1 :
        f ∈ gen x A ⊔ gen x B)
      subst f
      have ea := ih A ha hA (fun i hi => r i (ha.1 hi)) a (s.proj ma mb hu hd)
      have eb := ih B hb hB (fun i hi => r i (hb.1 hi)) b
        ((show Separates x I (b+a) by rw [add_comm]; exact s).proj mb ma
          ((union_comm B A).trans hu) hd.symm)
      have step := sum_rank ma mb
      have eq := Submodule.finrank_sup_add_finrank_inf_eq (gen x A) (gen x B)
      rw [hd.eq_bot,finrank_bot] at eq
      rw [hgen]
      omega
    · obtain ⟨i,hi⟩ := hI
      have ri := r i hi
      by_cases em : I.erase i = ∅
      · have u : I = {i} := by rw [← insert_erase hi,em,insert_empty_eq]
        rw [u,size_one,ri,gen_one,finrank_span_singleton (nonzero_rank_one ri)]
        omega
      · have hn := nonempty_iff_ne_empty.mpr em
        have sep := separates_erase h hi hn
        have e := ih (I.erase i) (erase_ssubset hi) hn (fun j hj => r j (mem_of_mem_erase hj))
          (x i) sep
        have he : gen x I = gen x (I.erase i) := by
          have u : I.erase i ∪ {i} = I := by rw [union_singleton,insert_erase hi]
          conv_lhs => rw [← u]
          rw [gen_union, gen_one, sup_eq_left.mpr
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr sep.1))]
        rw [he]
        omega

/-- Product dimension on a family without a direct coordinate splitting. -/
theorem product (hI : I.Nonempty) (r : ∀ i ∈ I, rk (x i) = 1) (c : ¬ Split x I) :
    size (gen x I) ≤ finrank k (gen x I) + 1 := by
  obtain ⟨i,hi⟩ := hI
  have u := rank_separating I ⟨_,hi⟩ r (x i)
    (separates_of_connected c (mem_gen hi) (nonzero_rank_one (r i hi)))
  rwa [r i hi] at u

/-- Partition into blocks carrying the product bound, with independent
tensor spans. The cardinality and dimension identities are explicit. -/
theorem product_partition {W : Type} [AddCommMonoid W] (y : ι → W) (x : ι → Maps k U V) (I : Finset ι)
    (r : ∀ i ∈ I, rk (x i) = 1) :
    ∃ P : Finset (Finset ι),
      (∀ B ∈ P, B ⊆ I ∧ B.Nonempty ∧ ¬ Split x B ∧
        size (gen x B) ≤ finrank k (gen x B) + 1) ∧
      (∀ i ∈ I, ∃ B ∈ P, i ∈ B) ∧
      (∑ B ∈ P, B.card) = I.card ∧
      (∑ B ∈ P, finrank k (gen x B)) = finrank k (gen x I) ∧
      (∑ B ∈ P, ∑ i ∈ B, y i) = ∑ i ∈ I, y i := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases h : Split x I
    · obtain ⟨A,B,hA,hB,hu,hd⟩ := h
      have ha := sides_lt r hu hd hB
      have hb := sides_lt r ((union_comm B A).trans hu) hd.symm hA
      obtain ⟨P,hP,cP,sP,dP,tP⟩ := ih A ha (fun i hi => r i (ha.1 hi))
      obtain ⟨Q,hQ,cQ,sQ,dQ,tQ⟩ := ih B hb (fun i hi => r i (hb.1 hi))
      have hab : Disjoint A B := by
        refine disjoint_left.mpr fun i ia ib => ?_
        exact nonzero_rank_one (r i (ha.1 ia)) (Submodule.disjoint_def.mp hd (x i)
          (mem_gen ia) (mem_gen ib))
      have pq : Disjoint P Q := by
        refine disjoint_left.mpr fun D hp hq => ?_
        obtain ⟨i,hi⟩ := (hP D hp).2.1
        exact disjoint_left.mp hab ((hP D hp).1 hi) ((hQ D hq).1 hi)
      refine ⟨P ∪ Q,?_,?_,?_,?_,?_⟩
      · intro D hD
        rcases mem_union.mp hD with hD|hD
        · exact ⟨(hP D hD).1.trans ha.1,(hP D hD).2⟩
        · exact ⟨(hQ D hD).1.trans hb.1,(hQ D hD).2⟩
      · intro i hi
        rw [← hu] at hi
        rcases mem_union.mp hi with ia|ib
        · obtain ⟨D,p,m⟩ := cP i ia
          exact ⟨D,mem_union_left _ p,m⟩
        · obtain ⟨D,q,m⟩ := cQ i ib
          exact ⟨D,mem_union_right _ q,m⟩
      · rw [sum_union pq,sP,sQ,← card_union_of_disjoint hab,hu]
      · have e := Submodule.finrank_sup_add_finrank_inf_eq (gen x A) (gen x B)
        rw [hd.eq_bot,finrank_bot,add_zero,← gen_union,hu] at e
        rw [sum_union pq,dP,dQ,e]
      · rw [sum_union pq,tP,tQ,← sum_union hab,hu]
    · by_cases hi : I.Nonempty
      · refine ⟨{I},?_,?_,by simp,by simp,by simp⟩
        · simpa only [mem_singleton,forall_eq] using
            (show I ⊆ I ∧ I.Nonempty ∧ ¬ Split x I ∧
              size (gen x I) ≤ finrank k (gen x I) + 1 from
              ⟨Subset.rfl,hi,h,product hi r h⟩)
        · exact fun i h' => ⟨I,mem_singleton_self _,h'⟩
      · have he := not_nonempty_iff_eq_empty.mp hi
        subst I
        refine ⟨∅,by simp, by simp, by simp, ?_,by simp⟩
        rw [sum_empty,gen_empty,finrank_bot]

/-- Addition on both factors bounds the total rank of a family of maps.
The first term measures the span of the images and the codimension of the
common kernel of all blocks together. -/
theorem finite_rank_loss (x : ι → Maps k U V) (I : Finset ι)
    (F : ι → Submodule k (Maps k U V)) (hm : ∀ i ∈ I, x i ∈ F i) :
    size (⨆ i ∈ I, F i) + (∑ i ∈ I, rk (x i)) ≤
      (∑ i ∈ I, size (F i)) + rk (∑ i ∈ I, x i) := by
  induction I using Finset.induction_on with
  | empty =>
    have u : output (⊥ : Submodule k (Maps k U V)) = ⊥ := by
      apply le_bot_iff.mp
      apply iSup_le
      intro f
      have e : f.val = 0 := by simpa only [Submodule.mem_bot] using f.property
      rw [e,LinearMap.range_eq_bot.mpr rfl]
    have v : vanish (⊥ : Submodule k (Maps k U V)) = ⊤ := by
      apply top_le_iff.mp
      intro y _ f hf
      have e : f = 0 := by simpa only [Submodule.mem_bot] using hf
      rw [e]
      rfl
    have he : (⨆ i ∈ (∅ : Finset ι), F i) = ⊥ := by
      apply le_bot_iff.mp
      exact iSup₂_le fun i hi => (notMem_empty i hi).elim
    rw [he,size,u,v,finrank_bot,finrank_top,zero_add,Nat.sub_self,sum_empty,add_zero]
    exact Nat.zero_le _
  | @insert i J h ih =>
    have hJ (j) (hj : j ∈ J) := hm j (mem_insert_of_mem hj)
    have hsum : ∑ j ∈ J, x j ∈ ⨆ j ∈ J, F j :=
      Submodule.sum_mem _ (fun j hj => (le_iSup₂ (f := fun j _ => F j) j hj) (hJ j hj))
    have step := sum_rank (hm i (mem_insert_self _ _)) hsum
    have e := ih hJ
    rw [sum_insert h,sum_insert h,sum_insert h,Finset.iSup_insert]
    omega

/-- A nonzero projected tensor costs at least one unit of rank loss. -/
theorem finite_nonzero_count (x : ι → Maps k U V) (I : Finset ι)
    (F : ι → Submodule k (Maps k U V)) (hm : ∀ i ∈ I, x i ∈ F i)
    (hs : ∑ i ∈ I, x i = 0) (keep : ι → Prop) [DecidablePred keep]
    (he : ∀ i ∈ I, keep i → x i ≠ 0) :
    size (⨆ i ∈ I, F i) + (∑ i ∈ I, if keep i then 1 else 0) ≤
      ∑ i ∈ I, size (F i) := by
  have sub : ∑ i ∈ I, (if keep i then 1 else 0) ≤ ∑ i ∈ I, rk (x i) := by
    refine sum_le_sum fun i hi => ?_
    split
    · exact positive (he i hi (by assumption))
    · exact Nat.zero_le _
  have q := finite_rank_loss x I F hm
  have hr : rk (0 : Maps k U V) = 0 := by
    rw [rk,LinearMap.range_eq_bot.mpr rfl,finrank_bot]
  rw [hs,hr,add_zero] at q
  exact (Nat.add_le_add (le_refl _) sub).trans q

end BeilinsonSoule.ProductRanks



set_option autoImplicit false

namespace BeilinsonSoule.WebRanks

open Finset

variable {ι : Type} [DecidableEq ι]

/-!
Finite rank argument for exterior relations on curve fields.

In the application d is transcendence degree, h is the rank of the
mixed quadratic products with the second factor projected modulo A,
and n is the dimension of the support of an alternating tensor.
The analytic jet estimate and the field realization are external inputs.
-/

def relative (d : Finset ι → ℕ) (A S : Finset ι) : ℕ :=
  d (A ∪ S) - d A

def score (d : Finset ι → ℕ) (A : Finset ι) : ℤ :=
  (A.card : ℤ) - 3 * d A

variable {d : Finset ι → ℕ} {I A R S : Finset ι}

omit [DecidableEq ι] in
theorem maximizer (I : Finset ι) (d : Finset ι → ℕ) :
    ∃ A ⊆ I, (∀ B ⊆ I, score d B ≤ score d A) ∧
      ∀ B ⊆ I, A.card < B.card → score d B < score d A := by
  obtain ⟨B,hB,hmax⟩ := I.powerset.exists_max_image (score d) (powerset_nonempty I)
  let M := I.powerset.filter fun X => score d X = score d B
  have hb : B ∈ M := mem_filter.mpr ⟨hB,rfl⟩
  obtain ⟨A,hA,hcard⟩ := M.exists_max_image card ⟨_,hb⟩
  obtain ⟨hAi,he⟩ := mem_filter.mp hA
  refine ⟨A,mem_powerset.mp hAi,?_,?_⟩
  · intro X hX
    rw [he]
    exact hmax _ (mem_powerset.mpr hX)
  · intro X hX hlt
    rw [he]
    have hx := mem_powerset.mpr hX
    exact lt_of_le_of_ne (hmax _ hx) fun eq =>
      hlt.not_ge (hcard _ (mem_filter.mpr ⟨hx,eq⟩))

theorem score_bound (s : S ⊆ I \ A) (hs : S.Nonempty)
    (ha : A ⊆ I)
    (maxi : ∀ B ⊆ I, A.card < B.card → score d B < score d A) :
    S.card < 3 * relative d A S := by
  have sub : A ∪ S ⊆ I := union_subset ha (s.trans sdiff_subset)
  have dis : Disjoint A S := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (s h')).2 h
  have card : (A ∪ S).card = A.card + S.card := card_union_of_disjoint dis
  have pos := card_pos.mpr hs
  have h := maxi _ sub (by omega)
  unfold score at h
  unfold relative
  omega

/-- Each block is nonempty. Dimensions of tensor spans and cardinalities
add over the blocks. The last line is the product bound on each block. -/
structure Blocks (d h : Finset ι → ℕ) (A S : Finset ι) (P : Finset (Finset ι)) : Prop where
  inside : ∀ B ∈ P, B ⊆ S
  nonempty : ∀ B ∈ P, B.Nonempty
  count : ∑ B ∈ P, B.card = S.card
  rank : ∑ B ∈ P, h B = h S
  bound : ∀ B ∈ P, d B + relative d A B ≤ h B + 1

variable {h : Finset ι → ℕ} {P : Finset (Finset ι)}

theorem small_layer (c : Blocks d h A S P)
    (thin : ∀ B ⊆ S, B.Nonempty → B.card < 3 * relative d A B)
    (le : ∀ B ⊆ S, relative d A B ≤ d B) :
    S.card ≤ 2 * h S := by
  rw [← c.count, ← c.rank, Finset.mul_sum]
  apply sum_le_sum
  intro B hB
  have hd := le B (c.inside B hB)
  have hs := thin B (c.inside B hB) (c.nonempty B hB)
  have hb := c.bound B hB
  omega

/-- Rank loss for addition in the two tensor factors, in numerical form. -/
def Residual (d : Finset ι → ℕ) (A R : Finset ι) (P : Finset (Finset ι)) : Prop :=
  2 * relative d A R + (∑ B ∈ P, if d B = relative d A B then 1 else 0)
    ≤ 2 * ∑ B ∈ P, relative d A B

theorem many_blocks (c : Blocks d h A R P)
    (le : ∀ B ⊆ R, relative d A B ≤ d B) (e : Residual d A R P) :
    2 * relative d A R ≤ h R := by
  have u : ∑ B ∈ P, 2 * relative d A B ≤
      ∑ B ∈ P, (h B + if d B = relative d A B then 1 else 0) := by
    refine sum_le_sum fun B hB => ?_
    have h₁ := c.bound B hB
    have h₂ := le B (c.inside B hB)
    split <;> omega
  rw [← Finset.mul_sum, sum_add_distrib, c.rank] at u
  unfold Residual at e
  omega

/-- Layer t is counted once for every additional jet past the first two. -/
def layer (R : Finset ι) (n : ι → ℕ) (t : ℕ) :=
  R.filter fun i => t + 2 < n i

omit [DecidableEq ι] in
theorem layer_subset (R : Finset ι) (n : ι → ℕ) (t : ℕ) : layer R n t ⊆ R :=
  filter_subset _ _

omit [DecidableEq ι] in
theorem count_layers (n : ι → ℕ) (N : ℕ) (bounds : ∀ i ∈ R, 2 ≤ n i ∧ n i ≤ N) :
    2 * R.card + (∑ t ∈ range N, (layer R n t).card) = ∑ i ∈ R, n i := by
  have ht (t : ℕ) : (layer R n t).card = ∑ i ∈ R, if t+2 < n i then 1 else 0 := by
    rw [← sum_filter]
    simp [layer]
  simp_rw [ht]
  rw [sum_comm]
  have hc : 2 * R.card = ∑ _i ∈ R, 2 := by simp [Nat.mul_comm]
  rw [hc, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  obtain ⟨hl,hu⟩ := bounds i hi
  have hr : (range N).filter (fun t => t + 2 < n i) = range (n i - 2) := by
    ext t
    rw [mem_filter, mem_range, mem_range]
    omega
  rw [hr]
  simp
  omega

/-- Twice the rank of the projected jet space is at most the sum of
the support dimensions. -/
def Jet (q h : Finset ι → ℕ) (R : Finset ι) (n : ι → ℕ) (N : ℕ) : Prop :=
  2 * (q R + h R + ∑ t ∈ range N, h (layer R n t)) ≤ ∑ i ∈ R, n i

omit [DecidableEq ι] in
theorem jet_lower {n : ι → ℕ} {N : ℕ} {q : Finset ι → ℕ}
    (bounds : ∀ i ∈ R, 2 ≤ n i ∧ n i ≤ N)
    (jets : Jet q h R n N) (layers : ∀ S ⊆ R, S.card ≤ 2 * h S) :
    q R + h R ≤ R.card := by
  have e : ∑ t ∈ range N, (layer R n t).card ≤
      ∑ t ∈ range N, 2 * h (layer R n t) :=
    sum_le_sum fun t _ => layers _ (layer_subset _ _ _)
  rw [← mul_sum] at e
  unfold Jet at jets
  have u := count_layers n N bounds
  omega

/-- Rank data on the complement of A. The final field counts components
where the projection preserves dimension. -/
structure Projected (I : Finset ι) (d : Finset ι → ℕ) (A : Finset ι)
    (n : ι → ℕ) (N : ℕ) (h : Finset ι → ℕ) : Prop where
  le : ∀ B ⊆ I \ A, relative d A B ≤ d B
  blocks : ∀ S ⊆ I \ A, ∃ P, Blocks d h A S P
  jets : Jet (relative d A) h (I \ A) n N
  full : ∃ P, Blocks d h A (I \ A) P ∧ (I ∉ P → Residual d A (I \ A) P)

/-- The integer part of the proof. If r < 3d, a maximizing set A must
be empty, the product has a single full block and r + 1 = 3d. -/
theorem extremal {n : ι → ℕ} {N : ℕ}
    (bounds : ∀ i ∈ I, 2 ≤ n i ∧ n i ≤ N)
    (ha : A ⊆ I) (dense : 3 * d A ≤ A.card)
    (thin : ∀ S ⊆ I \ A, S.Nonempty → S.card < 3 * relative d A S)
    (c : Projected I d A n N h) (hr : I.card < 3 * d I) :
    A = ∅ ∧ I.card + 1 = 3 * d I ∧
    h I + 1 = 2 * d I ∧ ∃ P, Blocks d h A I P ∧ I ∈ P := by
  have layers : ∀ S ⊆ I \ A, S.card ≤ 2 * h S := by
    intro S hS
    obtain ⟨P,hP⟩ := c.blocks S hS
    exact small_layer hP (fun B hB => thin B (hB.trans hS))
      (fun B hB => c.le B (hB.trans hS))
  have low := jet_lower (fun i hi => bounds i (sdiff_subset hi)) c.jets layers
  obtain ⟨P,b,e⟩ := c.full
  have card := card_sdiff_add_card_eq_card ha
  have qr : relative d A (I \ A) = d I - d A := by
    unfold relative
    rw [union_sdiff_of_subset ha]
  have hi : I ∈ P := by
    by_contra hn
    have H := many_blocks b c.le (e hn)
    omega
  have empty : A = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact (mem_sdiff.mp (b.inside I hi (ha hx))).2 hx
  have hB := b.bound I hi
  rw [sdiff_eq_self_of_disjoint (by rw [empty]; simp)] at low b
  have hd : d A = 0 := by
    rw [empty,card_empty] at dense
    rw [empty]
    omega
  have eq : relative d A I = d I := by
    rw [relative, hd,empty,empty_union,Nat.sub_zero]
  exact ⟨empty, by omega, by omega, P,b,hi⟩

theorem sharp_bound {n : ι → ℕ} {N : ℕ}
    (zero : d ∅ = 0) (bounds : ∀ i ∈ I, 2 ≤ n i ∧ n i ≤ N)
    (data : ∀ A ⊆ I, (∀ i ∈ I \ A, 0 < relative d A {i}) →
      ∃ h, Projected I d A n N h) :
    3 * d I ≤ I.card + 1 := by
  by_cases hr : I.card < 3 * d I
  · obtain ⟨A,ha,hm,hmax⟩ := maximizer I d
    have hd := hm ∅ (empty_subset _)
    rw [score, score, zero, card_empty] at hd
    have thin := fun (S : Finset ι) (hs : S ⊆ I \ A) (hn : S.Nonempty) =>
      score_bound hs hn ha hmax
    obtain ⟨h,c⟩ := data A ha fun i hi => by
      have u := thin {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)
      omega
    exact (extremal bounds ha (by omega) thin c hr).2.1.ge
  · omega

end BeilinsonSoule.WebRanks

namespace BeilinsonSoule.WebRanks

open Module Finset ProductRanks

variable {ι k U V Y Z : Type} [DecidableEq ι] [Field k]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
  [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
  {I A : Finset ι} {d : Finset ι → ℕ} {n : ι → ℕ} {N : ℕ}

def productDim (x : ι → Maps k U V) (S : Finset ι) : ℕ :=
  finrank k (gen x S)

/-- Concrete product matrices and the two-point evaluation of the
relation after passage to the quotient. Only the realization of the
ambient dimensions, the jet inequality and nonvanishing are assumed. -/
structure RankModel (I : Finset ι) (d : Finset ι → ℕ) (A : Finset ι)
    (n : ι → ℕ) (N : ℕ) (x : ι → Maps k U V) (y : ι → Maps k Y Z)
    (J : Finset ι → Submodule k (Maps k Y Z)) : Prop where
  le : ∀ B ⊆ I \ A, relative d A B ≤ d B
  one : ∀ i ∈ I \ A, rk (x i) = 1
  geom : ∀ B ⊆ I \ A, size (gen x B) = d B + relative d A B
  jets : Jet (relative d A) (productDim x) (I \ A) n N
  cancel : ∑ i ∈ I \ A, y i = 0
  retain : ∀ B ⊆ I \ A, B.Nonempty → B ≠ I → d B = relative d A B → ∑ i ∈ B, y i ≠ 0
  member : ∀ B ⊆ I \ A, (∑ i ∈ B, y i) ∈ J B
  dim : ∀ B ⊆ I \ A, size (J B) = 2 * relative d A B
  join : ∀ P : Finset (Finset ι), (∀ B ∈ P, B ⊆ I \ A) →
    (∀ i ∈ I \ A, ∃ B ∈ P, i ∈ B) → 2 * relative d A (I \ A) ≤ size (⨆ B ∈ P, J B)

variable {x : ι → Maps k U V} {y : ι → Maps k Y Z}
    {J : Finset ι → Submodule k (Maps k Y Z)}

omit [FiniteDimensional k Y] [FiniteDimensional k Z] in
theorem RankModel.partition (h : RankModel I d A n N x y J)
    (S : Finset ι) (hS : S ⊆ I \ A) :
    ∃ P, Blocks d (productDim x) A S P ∧
       (∀ i ∈ S, ∃ B ∈ P, i ∈ B) ∧ (∑ B ∈ P, ∑ i ∈ B, y i) = ∑ i ∈ S, y i := by
  obtain ⟨P,hP,cP,sP,dP,eP⟩ :=
    product_partition y x S (fun i hi => h.one i (hS hi))
  refine ⟨P,⟨fun B hp => (hP B hp).1,fun B hp => (hP B hp).2.1,sP,dP,?_⟩,cP,eP⟩
  intro B hp
  rw [← h.geom B ((hP B hp).1.trans hS)]
  exact (hP B hp).2.2.2

theorem RankModel.projected (h : RankModel I d A n N x y J) :
    Projected I d A n N (productDim x) := by
  refine ⟨h.le,?_,h.jets,?_⟩
  · intro S hS
    obtain ⟨P,hP,_⟩ := h.partition S hS
    exact ⟨P,hP⟩
  obtain ⟨P,hP,cP,eP⟩ := h.partition _ Subset.rfl
  refine ⟨P,hP,?_⟩
  intro hn
  have res := finite_nonzero_count (fun B => ∑ i ∈ B, y i) P J
    (fun B hp => h.member B (hP.inside _ hp)) (eP.trans h.cancel)
    (fun B => d B = relative d A B)
    (fun B hp => h.retain B (hP.inside B hp) (hP.nonempty B hp)
      (fun he => hn (he ▸ hp)))
  have e : (∑ B ∈ P, size (J B)) = 2 * ∑ B ∈ P, relative d A B := by
    rw [mul_sum]
    exact sum_congr rfl fun B hp => h.dim B (hP.inside B hp)
  rw [e] at res
  exact (Nat.add_le_add (h.join _ hP.inside cP) (le_refl _)).trans res

theorem matrix_bound (zero : d ∅ = 0) (bounds : ∀ i ∈ I, 2 ≤ n i ∧ n i ≤ N)
    (data : ∀ A ⊆ I, (∀ i ∈ I \ A, 0 < relative d A {i}) →
      ∃ (x : ι → Maps k U V) (y : ι → Maps k Y Z) (J : Finset ι → Submodule k (Maps k Y Z)),
        RankModel I d A n N x y J) :
    3 * d I ≤ I.card + 1 := by
  apply sharp_bound zero bounds
  intro A hA h
  obtain ⟨x,y,J,b⟩ := data A hA h
  exact ⟨_,b.projected⟩

end BeilinsonSoule.WebRanks
