import AnchorCore

/-!
The small-size gap for closed families. For a (d+1)-element set B,
let V consist of its vertices v for which B without v is a member.
Each pair (v,w) in V times its complement needs a separate member
which omits both of them and contains every other vertex of B.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

variable {H : Type} {d : ℕ} {S T B : Finset H} {C : Finset (Finset H)}

def omissions (C : Finset (Finset H)) (B : Finset H) : Finset H :=
  B.filter fun v => B.erase v ∈ C

def exteriorSets (C : Finset (Finset H)) (B : Finset H) :=
  C.filter fun T => ¬ T ⊆ B

private theorem restore {v w : H} (_hv : v ∈ B) (hw : w ∈ B)
    (h : (B.erase v).erase w ⊆ T) (hm : v ∈ T) (hb : B.card = d+1) (ht : T.card = d) :
    B.erase w = T := by
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_erase_of_mem hw,hb,ht]; omega)
  intro x hx
  obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
  by_cases e : x = v
  · rwa [e]
  exact h (Finset.mem_erase.mpr ⟨hne,Finset.mem_erase.mpr ⟨e,hx⟩⟩)

theorem ridge_partner (h : ClosedFamily d C) (hb : B.card = d+1)
    {v w : H} (hv : v ∈ omissions C B) (hw : w ∈ B \ omissions C B) :
    ∃ T ∈ exteriorSets C B, v ∉ T ∧ w ∉ T ∧ (B.erase v).erase w ⊆ T := by
  obtain ⟨hw,hw'⟩ := Finset.mem_sdiff.mp hw
  have hn : w ≠ v := fun e => hw' (e ▸ hv)
  obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp hv
  obtain ⟨T,ht,he,hs⟩ := h.2.2 _ hv' w (Finset.mem_erase.mpr ⟨hn,hw⟩)
  have noV : v ∉ T := fun hvT => hw' (Finset.mem_filter.mpr
    ⟨hw,(restore hv hw hs hvT hb (h.2.1 T ht)).symm ▸ ht⟩)
  have noW : w ∉ T := by
    intro hwT
    rw [Finset.erase_right_comm] at hs
    exact he (restore hw hv hs hwT hb (h.2.1 _ ht)).symm
  refine ⟨T,Finset.mem_filter.mpr ⟨ht,?_⟩,noV,noW,hs⟩
  intro sub
  have e : T ⊆ B.erase v := Finset.subset_erase.mpr ⟨sub,noV⟩
  exact he (Finset.eq_of_subset_of_card_le e (by
    rw [Finset.card_erase_of_mem hv,hb,h.2.1 _ ht]; omega))

theorem pair_count (h : ClosedFamily d C) (hb : B.card = d+1) :
    (omissions C B).card * (B \ omissions C B).card ≤ (exteriorSets C B).card := by
  let V := omissions C B
  let W := B \ V
  have pick (x : ↥V × ↥W) := ridge_partner h hb x.1.prop x.2.prop
  choose T hT hv hw hs using pick
  let f : (↥V × ↥W) → ↥(exteriorSets C B) := fun x => ⟨T x,hT x⟩
  have inj : Function.Injective f := by
    intro x y he
    have e : T x = T y := congrArg Subtype.val he
    have yv := hv y
    have yw := hw y
    rw [← e] at yv yw
    have hxy : y.1.val ≠ x.2.val := fun h =>
      (Finset.mem_sdiff.mp x.2.prop).2 (h ▸ y.1.prop)
    have hyx : y.2.val ≠ x.1.val := fun h =>
      (Finset.mem_sdiff.mp y.2.prop).2 (h.symm ▸ x.1.prop)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · by_contra hn
      exact yv (hs x (Finset.mem_erase.mpr ⟨hxy,Finset.mem_erase.mpr
        ⟨Ne.symm hn,(Finset.mem_filter.mp y.1.prop).1⟩⟩))
    · by_contra hn
      exact yw (hs x (Finset.mem_erase.mpr ⟨Ne.symm hn,Finset.mem_erase.mpr
        ⟨hyx,(Finset.mem_sdiff.mp y.2.prop).1⟩⟩))
  have := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at this

theorem omission_total (C : Finset (Finset H)) (B : Finset H) :
    (omissions C B).card + (exteriorSets C B).card ≤ C.card := by
  let f : H → Finset H := B.erase
  have inj : Set.InjOn f (↑(omissions C B) : Set H) := by
    intro x hx y _ e
    by_contra hn
    have hh := Finset.mem_erase.mpr ⟨hn,(Finset.mem_filter.mp hx).1⟩
    change B.erase x = B.erase y at e
    rw [← e] at hh
    exact Finset.notMem_erase _ _ hh
  have sub : (omissions C B).image f ⊆ C \ exteriorSets C B := by
    intro T ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv).2,fun he => ?_⟩
    exact (Finset.mem_filter.mp he).2 (Finset.erase_subset _ _)
  have hh := Finset.card_le_card sub
  have he : exteriorSets C B ⊆ C := Finset.filter_subset _ _
  rw [Finset.card_image_of_injOn inj,Finset.card_sdiff_of_subset he] at hh
  have := Finset.card_le_card he
  omega

theorem all_omissions (h : ClosedFamily d C) (hs : C.card < 2*d) (hb : B.card = d+1)
    (hk : 2 ≤ (omissions C B).card) : (omissions C B).card = d+1 := by
  have sub : omissions C B ⊆ B := Finset.filter_subset _ _
  have small := Finset.card_le_card sub
  by_contra hn
  have hle : (omissions C B).card ≤ d := by omega
  have hh := pair_count h hb
  have hm := omission_total C B
  rw [Finset.card_sdiff_of_subset sub,hb] at hh
  have hn' := Nat.sub_add_cancel (show (omissions C B).card ≤ d+1 by omega)
  have hp := Nat.mul_le_mul_right (d+1-(omissions C B).card-1) hk
  have he : (omissions C B).card * (d+1-(omissions C B).card) =
      (omissions C B).card * (d+1-(omissions C B).card-1) + (omissions C B).card := by
    conv_lhs => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ d+1-(omissions C B).card by omega)]
    rw [Nat.mul_add,Nat.mul_one]
  omega

#print axioms ridge_partner
#print axioms pair_count
#print axioms omission_total
#print axioms all_omissions

end WeightProof.Anchor
