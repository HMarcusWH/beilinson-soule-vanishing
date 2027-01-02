import TwinCircuits

/-!
A nonconstant output cannot be captured with boundedly many faces and an arbitrary correction on any fixed finite support over the ground field.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Spread

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton


open Filter SixPoint.Elimination PatternTransfer AbelianGrowth Compact
local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {R S : Type} [CommRing R] [CommRing S]


open WeightProof.FieldTest

variable {E K : Type} [Field E] [Field K] {T : Test r n}

open WeightProof.Twin

theorem difference_of_constant {x : Chain (SquareGL (Twin.Star F) n)} {y : Chain (SquareGL F n)}
    (h : x - push (SquareGL.map (std F) n) y ∈ Boundary _ d) : diff x ∈ Boundary _ d := by
  have ht := (Boundary _ d).sub_mem (push_boundary (SquareGL.map (left F) n) h)
    (push_boundary (SquareGL.map (right F) n) h)
  rw [map_sub,map_sub,sub_sub_sub_comm] at ht
  change diff x - diff (push (SquareGL.map (std F) n) y) ∈ Boundary _ d at ht
  rwa [from_base,sub_zero] at ht

theorem standard_sample (i : ℕ) (y : Chain (SquareGL F n)) :
    push (Ev (seq F) n i) (push (SquareGL.map (constant F) n) y) = y := by
  have h : (Ev (seq F) n i).comp (SquareGL.map (constant F) n) = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    ext a b
    rfl
  rw [push_push,h,push_id]

theorem avoid (z : Chain (SquareGL (ℕ → F) n))
    (h : diff (push (QuotientMap (seq F) n) z) ∉ Boundary _ d)
    (k : ℕ) (D : Finset (Slat (SquareGL F n))) :
    ∀ᶠ i in 𝓤, ∀ y ∈ On D, ¬ Filled d k (push (Ev (seq F) n i) z - y) := by
  let hit (i : ℕ) := ∃ y ∈ On D, Filled d k (push (Ev (seq F) n i) z - y)
  have ex (i : ℕ) : ∃ v ∈ Graded (SquareGL F n) (d+1), v.support.card ≤ k ∧
      (hit i → ∃ y ∈ On D, bd v = push (Ev (seq F) n i) z - y) := by
    by_cases hw : hit i
    · obtain ⟨y,hy,v,hv,he,hc⟩ := hw
      exact ⟨v,hv,hc,fun _ => ⟨y,hy,he⟩⟩
    exact ⟨0,zero_mem _,by simp,fun ht => (hw ht).elim⟩
  choose v hv hc he using ex
  obtain ⟨A,V,hV⟩ := lift_family (Ev (seq F) n) (Residue.glue (seq F) n) v hv hc
  obtain ⟨B,hB⟩ := image_on bd A
  obtain ⟨C,hC⟩ := image_on (push (SquareGL.map (constant F) n)) D
  let W := On (B ∪ (z.support ∪ C))
  have p : On B ≤ W := Finsupp.supported_mono Finset.subset_union_left
  have u : z ∈ W := (Finsupp.mem_supported _ _).mpr
    (Finset.subset_union_left.trans Finset.subset_union_right)
  have l : On C ≤ W := Finsupp.supported_mono
    (Finset.subset_union_right.trans Finset.subset_union_right)
  refine (eventually_push (QuotientMap (seq F) n) (Ev (seq F) n)
    (Residue.map_eq_iff (seq F) UF n) (B ∪ (z.support ∪ C))).mono ?_
  intro i hi y hy hf
  obtain ⟨w,hw,ew⟩ := he i ⟨y,hy,hf⟩
  obtain ⟨h₁,h₂,h₃⟩ := hV i
  have hh := (hi _ (W.sub_mem (p (hB _ h₂)) (W.sub_mem u (l (hC w hw))))).mpr (by
    rw [map_sub,map_sub,← bd_push,h₃,ew,standard_sample,sub_self])
  rw [map_sub,map_sub,← bd_push,push_push,sub_eq_zero] at hh
  exact h (difference_of_constant (y := w) ⟨_,push_graded _ h₁,hh⟩)

#print axioms difference_of_constant
#print axioms standard_sample
#print axioms avoid

end WeightProof.Spread
